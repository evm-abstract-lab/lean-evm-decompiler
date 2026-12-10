#!/usr/bin/env python3
"""Compare saved reading CLI outputs without invoking the decompiler.

Attribute direct vPC = mload(...) occurrences to actual fixture instructions.
Report alternate bindings, deletion/duplication, exact changed hunks and finite
overlay expression sizes separately. The results describe emitted text.
"""

import argparse
import bisect
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess

from bench_memory_reading import code_only, visible_metrics


BINDING = re.compile(r"^\s*v(\d+)\s*=\s*(?![=])(.+?)\s*$")
RAW = re.compile(r"\bmload\s*\(")
SCALAR = re.compile(r"\bv(\d+)\b")
TAG = re.compile(r"\bbyte(?:Scalar|Part|Layout)(\d+)_\d+\b")
LOCAL_DEFINITION = re.compile(r"^\s*(byte(?:Scalar|Part|Layout)(\d+)_\d+)\s*=\s*(?!=)(.*)")
CAPTURE = re.compile(r"\bbytes(\d+)\b")
CAPTURE_DEFINITION = re.compile(r"^\s*bytes(\d+)\s*=(?!=)")
TUPLE_DEFINITION = re.compile(r"^\s*\(\s*v(\d+)\s*,")
OVERLAY = re.compile(r"\b(overlay_image|overlay_slice|patch_window)\s*\(")
HUNK = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
LITERAL_LOAD = re.compile(r"mload\s*\(\s*(0x[0-9a-fA-F]+|\d+)\s*\)$")
METRICS = ("lines", "bytes", "mload", "mstore", "mstore8", "copies", "memory_windows",
           "raw_return", "raw_revert", "raw_hash", "call_raw_input", "calls",
           "returndata_tuple_bindings", "overlay_slices", "max_line_length")


def decode_instructions(fixture):
    source = fixture.read_text().strip().removeprefix("0x").removeprefix("0X")
    data = bytes.fromhex(source)
    instructions = {}
    pc = 0
    while pc < len(data):
        opcode = data[pc]
        instructions[pc] = opcode
        pc += 1 + (opcode - 0x5f if 0x60 <= opcode <= 0x7f else 0)
    return instructions, hashlib.sha256(data).hexdigest()


def overlay_sizes(code, text):
    """Measure each balanced expression independently, including nested calls."""
    line_starts = [0] + [m.end() for m in re.finditer("\n", code)]
    starts = {match.end() - 1: match for match in OVERLAY.finditer(code)}
    sizes = defaultdict(list)
    stack = []
    for bracket in re.finditer(r"[()]", code):
        pos = bracket.start()
        if bracket.group() == "(":
            stack.append(starts.get(pos))
        elif stack:
            match = stack.pop()
            if match is not None:
                first = bisect.bisect_right(line_starts, match.start())
                last = bisect.bisect_right(line_starts, pos)
                sizes[match[1]].append({
                    "first_line": first, "last_line": last, "lines": last - first + 1,
                    "bytes": len(text[match.start():pos + 1].encode()),
                })
    if any(match is not None for match in stack):
        raise ValueError("output has an unterminated overlay expression")
    result = {}
    for name in ("overlay_slice", "overlay_image", "patch_window"):
        extents = sizes[name]
        lengths = sorted(item["bytes"] for item in extents)
        result[name] = {
            "occurrences": len(extents),
            "total_bytes_including_nested": sum(lengths),
            "p95_bytes": lengths[(95 * len(lengths) - 1) // 100] if lengths else 0,
            "max_lines": max((item["lines"] for item in extents), default=0),
            "largest_by_bytes": sorted(extents, key=lambda item: -item["bytes"])[:3],
        }
    return result


def bracket_delta(line):
    return line.count("(") + line.count("[") - line.count(")") - line.count("]")


def direct_mload(rhs):
    """A direct binding ends at the closing parenthesis of its outer MLOAD."""
    match = RAW.match(rhs)
    if not match:
        return False
    depth = 1
    for index in range(match.end(), len(rhs)):
        char = rhs[index]
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                return not rhs[index + 1:].strip()
    return False


class Output:
    def __init__(self, path, actual_sites):
        self.path = path.resolve()
        raw_bytes = self.path.read_bytes()
        text = raw_bytes.decode("utf-8")
        code = code_only(text)
        self.code_lines = code.splitlines()
        self.lines = text.splitlines(keepends=True)
        self.bindings = defaultdict(list)
        self.reference_lines = defaultdict(list)
        self.raw_counts = Counter()
        self.line_sites = defaultdict(set)
        self.capture_definitions = defaultdict(list)
        self.scalar_definitions = set()
        self.layout_starts = {}
        first_local = {}
        unbound = []
        for number, line in enumerate(self.code_lines, 1):
            self.line_sites[number].update(int(site) for site in TAG.findall(line))
            if local := LOCAL_DEFINITION.match(line):
                first_local.setdefault(int(local[2]), number)
            if capture := CAPTURE_DEFINITION.match(line):
                self.capture_definitions[int(capture[1])].append(number)
            if result := TUPLE_DEFINITION.match(line):
                self.scalar_definitions.add(int(result[1]))
            raw_count = len(RAW.findall(line))
            bind = BINDING.match(line)
            if bind:
                pc, rhs = int(bind[1]), bind[2]
                self.line_sites[number].add(pc)
                self.scalar_definitions.add(pc)
                self.layout_starts[number] = first_local.pop(pc, number)
                # The renderer may lay out a scalar expression on several
                # lines. Preserve the entire operand even when its first line
                # matches the opposite output byte for byte.
                last = number
                depth = bracket_delta(rhs)
                parts = [rhs]
                while depth > 0 and last < len(self.code_lines):
                    continuation = self.code_lines[last].strip()
                    depth += bracket_delta(continuation)
                    parts.append(continuation)
                    last += 1
                rhs = " ".join(parts)
                direct = direct_mload(rhs)
                self.bindings[pc].append({"line": number, "last_line": last, "rhs": rhs,
                                          "direct_mload": direct})
                if direct:
                    self.raw_counts[pc] += 1
                    raw_count -= 1
            # Only RHS references are uses. A disappeared assignment with no
            # surviving uses has a different interpretation from a retained
            # vPC use whose binding the scalar projection moved or renamed.
            used = {int(site) for site in SCALAR.findall(bind[2] if bind else line)}
            for site in used & actual_sites:
                self.reference_lines[site].append(number)
            if raw_count:
                unbound.append({"line": number, "count": raw_count})
        visible = visible_metrics(text)
        if sum(self.raw_counts.values()) + sum(x["count"] for x in unbound) != visible["mload"]:
            raise ValueError(f"unaccounted mload occurrence in {path}")
        self.summary = {
            "path": str(self.path), "sha256": hashlib.sha256(raw_bytes).hexdigest(),
            "visible": {key: visible[key] for key in METRICS},
            "direct_raw_bound_occurrences": sum(self.raw_counts.values()),
            "direct_raw_bound_unique_pcs": len(self.raw_counts),
            "non_mload_instruction_pcs_with_direct_raw_bindings": sorted(set(self.raw_counts) - actual_sites),
            "raw_without_direct_binding": unbound,
            "overlay_expression_sizes": overlay_sizes(code, text),
        }

    def slice(self, first, count):
        if not count:
            return {"first_line": None, "last_line": None, "lines": 0, "bytes": 0, "overlay_calls": {}}
        begin = first - 1
        span = "\n".join(self.code_lines[begin:begin + count])
        return {"first_line": first, "last_line": first + count - 1, "lines": count,
                "bytes": sum(len(line.encode()) for line in self.lines[begin:begin + count]),
                "overlay_calls": dict(Counter(OVERLAY.findall(span)))}


def layout_dependencies(output, pc, binding, instructions):
    """Inspect the rendered if/else tree that supplies one replacement read.

    A temporary is available after a branch when both arms define it. Captured
    bytes and scalars come from other sites: list their physical instructions
    and printed definitions without inferring dominance from source ordering.
    """
    bind_line = binding["line"]
    last = binding["last_line"]
    first = output.layout_starts[bind_line]

    def indent(number):
        line = output.code_lines[number - 1]
        return len(line) - len(line.lstrip())

    # A guarded choice may open one or more levels before the first temporary.
    # Its enclosing program block already has the final binding's indentation.
    while first > 1 and indent(first) > indent(bind_line):
        first -= 1
    names, captures, scalars, encoded_words = set(), set(), set(), set()
    stack, issues = [], []
    branch_count = 0
    depth, statement = 0, ""
    for number in range(first, last + 1):
        line = output.code_lines[number - 1].strip()
        statement = statement + " " + line if statement else line
        depth += bracket_delta(line)
        if depth > 0:
            continue
        if depth < 0:
            issues.append({"line": number, "reason": "unbalanced expression"})
            break
        line, statement = statement, ""
        if line == "} else {" and stack and stack[-1][1] is None:
            start, _ = stack[-1]
            stack[-1] = (start, names)
            names = set(start)
        elif line == "}" and stack:
            start, then = stack.pop()
            names.intersection_update(then if then is not None else start)
        elif "{" in line or "}" in line:
            if line.startswith("if ") and line.endswith(" {"):
                stack.append((set(names), None))
                branch_count += 1
            else:
                issues.append({"line": number, "reason": "unrecognized control syntax"})
        local = LOCAL_DEFINITION.match(line)
        scalar = BINDING.match(line)
        rhs = line
        if local:
            rhs = local[3]
        elif scalar:
            rhs = scalar[2]
        for tag in TAG.finditer(rhs):
            if int(tag[1]) == pc and tag[0] not in names:
                issues.append({"line": number, "unassigned_local": tag[0]})
        if local:
            names.add(local[1])
        captures.update(map(int, CAPTURE.findall(rhs)))
        scalars.update(map(int, SCALAR.findall(rhs)))
        encoded_words.update(map(int, re.findall(r"\bbe32\(v(\d+)\)", rhs)))
    if stack or depth:
        issues.append({"line": last, "reason": "incomplete layout scope"})

    def origin(site):
        op = instructions.get(site)
        return {"pc": site, "opcode": f"0x{op:02x}" if op is not None else None}

    return {
        "first_line": first, "last_line": last, "if_branches": branch_count,
        "local_assignment_issues": issues,
        "captured_bytes": [dict(origin(site), definition_lines=output.capture_definitions[site])
                           for site in sorted(captures)],
        "be32_scalar_inputs": [origin(site) for site in sorted(encoded_words)],
        "scalar_references_without_printed_definition": sorted(scalars - output.scalar_definitions),
    }


def changed_hunks(before, after, interesting):
    proc = subprocess.run(
        ["git", "diff", "--no-index", "--text", "--histogram", "--unified=0", "--no-ext-diff",
         "--no-textconv", "--color=never", "--", str(before.path), str(after.path)],
        capture_output=True, check=False)
    if proc.returncode not in (0, 1):
        raise RuntimeError(proc.stderr.decode("utf-8", errors="replace"))
    hunks = []
    for line in proc.stdout.decode("utf-8").splitlines():
        header = HUNK.match(line)
        if not header:
            continue
        left, left_count, right, right_count = (
            int(value) if value is not None else 1 for value in header.groups())
        owners = set()
        for output, start, count in ((before, left, left_count), (after, right, right_count)):
            for n in range(start, start + count):
                owners.update(output.line_sites[n] & interesting)
        hunks.append({"id": len(hunks) + 1, "associated_changed_read_pcs": sorted(owners),
                      "before": before.slice(left, left_count), "after": after.slice(right, right_count)})
    return hunks


def compare(before, after, actual_sites, instructions):
    def binding_signature(output, pc):
        return [(binding["rhs"] if binding["direct_mload"] else None)
                for binding in output.bindings.get(pc, [])]

    changed = {pc for pc in before.raw_counts.keys() | after.raw_counts.keys()
               if binding_signature(before, pc) != binding_signature(after, pc)}
    hunks = changed_hunks(before, after, changed) if before.summary["sha256"] != after.summary["sha256"] else []
    deltas = {key: after.summary["visible"][key] - before.summary["visible"][key] for key in METRICS}
    for key in ("lines", "bytes"):
        if sum(hunk["after"][key] - hunk["before"][key] for hunk in hunks) != deltas[key]:
            raise ValueError(f"diff hunks do not cover the exact output {key} delta")
    entries = []
    for pc in sorted(changed):
        old, new = before.raw_counts[pc], after.raw_counts[pc]
        if old and not new:
            status = "only_nonraw_bindings_after" if after.bindings.get(pc) else "no_binding_after"
        elif new and not old:
            status = "new_direct_raw_binding"
        elif old == new:
            status = "raw_operands_or_occurrence_structure_changed"
        else:
            status = "raw_occurrences_decreased" if new < old else "raw_occurrences_increased"
        entries.append({
            "pc": pc, "source_instruction_is_mload": pc in actual_sites, "status": status,
            "before_raw": old, "after_raw": new,
            "before_bindings": before.bindings.get(pc, []), "after_bindings": after.bindings.get(pc, []),
            "replacement_layouts": [layout_dependencies(after, pc, binding, instructions)
                                    for binding in after.bindings.get(pc, [])
                                    if old > new and not binding["direct_mload"]],
            "before_scalar_use_lines": before.reference_lines.get(pc, []),
            "after_scalar_use_lines": after.reference_lines.get(pc, []),
            "related_hunks": [part["id"] for part in hunks if pc in part["associated_changed_read_pcs"]],
        })
    return {
        "before": before.summary, "after": after.summary,
        "visible_delta": deltas,
        "changed_direct_mload_sites": entries, "changed_hunks": hunks,
    }


def ordinary_write_pairs(instructions, before, after):
    """Static same-literal window with only ordinary stores between two reads."""
    # Split at real EVM branch entrances, terminators, calls, creates, and
    # copying writers; identical vPC spellings alone do not prove execution.
    barriers = {0x00, 0x37, 0x39, 0x3c, 0x3e, 0x56, 0x57, 0x5b, 0x5e,
                0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xfa, 0xfd, 0xfe, 0xff}
    earlier = {}
    stores = []
    result = []
    for pc, opcode in instructions.items():
        if opcode in barriers:
            earlier.clear()
            stores.clear()
        elif opcode in (0x52, 0x53):
            stores.append(pc)
        elif opcode == 0x51 and pc in before.raw_counts:
            # Compare only sites for which *all* printed bindings exhibit the
            # same direct literal load, even in duplicated structured scopes.
            literals = set()
            for binding in before.bindings[pc]:
                direct = LITERAL_LOAD.fullmatch(binding["rhs"])
                literals.add(int(direct[1], 16 if direct[1].startswith("0x") else 10)
                             if direct else None)
            if len(literals) != 1 or None in literals:
                continue
            address = literals.pop()
            prior = earlier.get(address)
            if prior and len(stores) > prior[1]:
                result.append({
                    "literal_address": address, "earlier_mload_pc": prior[0], "later_mload_pc": pc,
                    "intervening_ordinary_writes": [
                        {"pc": writer, "opcode": "MSTORE" if instructions[writer] == 0x52 else "MSTORE8"}
                        for writer in stores[prior[1]:]],
                    "before_raw_occurrences": before.raw_counts[pc], "after_raw_occurrences": after.raw_counts[pc],
                    "after_direct_or_replacement_rhs": sorted({b["rhs"] for b in after.bindings.get(pc, [])}),
                })
            earlier[address] = (pc, len(stores))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--fixture", type=Path, required=True, help="original EVM bytecode hex")
    parser.add_argument("--output", type=Path, help="JSON report (default stdout)")
    args = parser.parse_args()
    instructions, digest = decode_instructions(args.fixture)
    sites = {pc for pc, opcode in instructions.items() if opcode == 0x51}
    before, after = (Output(path, sites) for path in (args.before, args.after))
    report = {
        "schema": 1, "fixture_bytes_sha256": digest, "fixture_physical_mload_pcs": len(sites),
        "method": ("Bindings describe printed occurrences, including repeated structured scopes. "
                   "A vanished binding can have been inlined or removed. A nonraw binding is lexical "
                   "evidence, not a proof of equivalent bytes or of retired writes. Hunk attribution "
                   "uses vPC assignments and site-owned bytePart/byteLayout/byteScalar names. A hunk "
                   "may be shared by several sites. Overlay byte lengths include their nested expressions. "
                   "Replacement layouts check definite assignment of site-local names across printed "
                   "if/else arms; global definition presence does not establish dominance. "
                   "Ordinary-write pairs describe a syntactically linear bytecode interval and do not "
                   "establish reachability, dynamic nonaliasing, or availability of sampled inputs."),
        "ordinary_write_pairs_visible_before": ordinary_write_pairs(instructions, before, after),
        **compare(before, after, sites, instructions),
    }
    encoded = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
