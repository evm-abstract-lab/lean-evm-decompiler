#!/usr/bin/env python3
"""Compare prebuilt reading CLIs across fixtures, views and explicit profiles.

Uses Unix wait4 for each process's wall time, CPU time and peak RSS. It never
builds executables or includes CI time. Run when other CPU-heavy work is idle.
Counts describe printed occurrences, not distinct source PCs or runtime events.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time


CALL_NAME = r"evm\.(?:call|callcode|delegatecall|staticcall)"
CALL = re.compile(r"\b" + CALL_NAME + r"\s*\(")
MEMORY = re.compile(r"\bmemory\s*\[")
METRIC_NOTES = {
    "scope": "Printed occurrences, including structured-view duplication; not distinct PCs or executed operations.",
    "comments_and_strings": "Operation counts exclude quoted text and comments; line/byte sizes include the complete output.",
    "call_legacy_raw_input": "Calls with both input_offset and input_size named fields.",
    "call_input_data_memory": "Calls whose input_data expression contains at least one physical memory[...] window.",
    "call_input_data_memory_windows": "memory[...] occurrences inside CALL input_data expressions; one call can contain several alternatives.",
    "call_raw_input": "Union of legacy offset/size calls and calls with memory[...] in input_data, counting each call once. Includes explicit zero-length legacy windows; inspect call_legacy_zero_input before inferring recovery gains.",
    "call_legacy_zero_input": "Legacy windows whose input_size is a literal decimal/hexadecimal zero; no symbolic expression is evaluated by this counter.",
    "call_input_data_empty": "Calls with input_data=empty. A legacy zero-length window can become this spelling without recovering additional bytes.",
    "call_guarded_output_buffer": "CALL reads a region of words captured from an actual copy loop. on_gap retains a lazy physical fallback.",
    "call_cursor_frame": "CALL uses frame.data from a frame whose cursor can alias a field. Only exact ABI frames are independent of the old memory.",
    "physical_array_headers": "Length views read the currently reaching memory header. Element counts exclude these reads.",
    "notation_change": "Replacing input_offset/input_size with input_data=memory[...] exposes an existing raw input window; it is not a newly introduced memory read.",
    "call_input_data_without_memory": "input_data expressions without a memory[...] spelling; this lexical count alone is not a semantic recovery proof.",
    "returndata_tuple_bindings": "Printed (status, returndataN) CALL result bindings, not additional calls or caller-memory writes.",
    "call_output_offsets": "Visible CALL output-window operands. Capacity is not actual returned length or guaranteed overwrite length.",
    "memory_windows": "All visible memory[...] spellings. Compare call_raw_input as well when input notation differs.",
    "timing": "Fresh CLI processes; no warm-up phase. Version order alternates within each repeated fixture/view/profile case.",
    "revision_labels": "Optional caller-supplied revision labels; binary SHA256 identifies what actually ran. Labels alone do not prove build provenance.",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def code_only(text):
    """Blank quoted payloads/comments without moving any character positions."""
    result = list(text)
    index = 0
    while index < len(text):
        start = index
        if text[index] in "\"'":
            quote = text[index]
            index += 1
            while index < len(text):
                if text[index] == "\\":
                    index += 2
                elif text[index] == quote:
                    index += 1
                    break
                else:
                    index += 1
        elif text.startswith("//", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif text.startswith("/*", index):
            end = text.find("*/", index + 2)
            index = len(text) if end < 0 else end + 2
        else:
            index += 1
            continue
        for position in range(start, min(index, len(text))):
            if text[position] != "\n":
                result[position] = " "
    return "".join(result)


def call_fields(code, opening):
    """Split one complete CALL at top-level commas, preserving nested values.

    Matching all delimiter kinds avoids confusing a memory window's `length=`
    or a nested layout expression with a named CALL argument. Quoted payloads
    have already been blanked. Refuse malformed text instead of miscounting it.
    """
    stack = ["("]
    closing = {")": "(", "]": "[", "}": "{"}
    start = opening + 1
    parts = []
    for index in range(start, len(code)):
        char = code[index]
        if char in "([{":
            stack.append(char)
        elif char in ")]}":
            if not stack or stack.pop() != closing[char]:
                raise ValueError(f"mismatched CALL delimiter at character {index}")
            if not stack:
                parts.append(code[start:index])
                fields = {}
                for part in parts:
                    match = re.match(r"\s*(\w+)\s*=\s*(.*)\Z", part, re.S)
                    if match:
                        name, value = match.groups()
                        if name in fields:
                            raise ValueError(f"duplicate CALL field {name!r} at character {opening}")
                        fields[name] = value
                return fields
        elif char == "," and len(stack) == 1:
            parts.append(code[start:index])
            start = index + 1
    raise ValueError(f"unterminated CALL at character {opening}")


def visible_metrics(text):
    code = code_only(text)
    count = lambda pattern: len(re.findall(pattern, code, re.M))
    metrics = {
        "lines": len(text.splitlines()), "bytes": len(text.encode("utf-8")),
        "mload": count(r"\bmload\s*\("),
        "mstore": count(r"\bmstore\s*\("),
        "cursor_mload": count(r"\bmload\s*\(\s*0x40\s*\)"),
        "cursor_mstore": count(r"\bmstore\s*\(\s*0x40\s*,"),
        "mstore8": count(r"\bmstore8\s*\("),
        "packed_allocations": count(r"\bmemory\.allocatePacked\s*\("),
        "packed_word_allocations": count(r"\bmemory\.packWords\s*\("),
        "packed_hash_inputs": count(r"\bkeccak256\s*\(\s*packed\d+\.data\s*\)"),
        "indexed_physical_writes": count(r"^\s*word_array_at\s*\("),
        "physical_array_headers": count(r"\)\.length\b"),
        "indexed_physical_reads": count(r"\bword_array_at\s*\(") - count(r"^\s*word_array_at\s*\(") - count(r"\)\.length\b"),
        "calldata_word_arrays": count(r"\bmemory\.copyCalldataWords\("),
        "return_byte_arrays": count(r"\bmemory\.copyReturnBytes\("),
        "calldata_end_fills": count(r"\bmemory\.clearFromCalldataEnd\("),
        "reserved_word_arrays": count(r"\bmemory\.reserveWords\("),
        "exact_word_frames": count(r"\bmemory\.abiFrame\("),
        "cursor_word_frames": count(r"\bmemory\.cursorFrame\("),
        "selector_byte_objects": count(r"\bmemory\.buildSelectorBytes\("),
        "dynamic_abi_heads": count(r"\bmemory\.beginDynamicABI\("),
        "captured_output_windows": count(r"\boutput\d+\.read\("),
        "output_cursor_reads": count(r"\boutput\d+\.cursor\b"),
        "joined_byte_words": count(r"\bresultBytes\d+\.(?:length\b|word\()"),
        "returned_cursor_reads": count(r"\bcursor_after_output\("),
        "returned_frame_words": count(r"\babi\.returnWordOrFrame\("),
        "physical_word_moves": count(r"\b(?:memory|output\d+)\.(?:copyWord|copyMaskedWord|clearWordBits|writeSelector|storeWord)\("),
        "immutable_region_word_reads": count(r"\bwords32\s*\("),
        "sampled_word_updates": count(r"\bword_after_stores\s*\("),
        "static_abi_frames": count(r"\babi\.encodeWithSelector\s*\("),
        "guarded_abi_frames": count(r"\babi\.match_static\s*\("),
        "symbolic_error_frames": count(r"\babi\.errorFrame\s*\("),
        "encoded_prefix_reverts": count(r"\brevert_bytes\s*\(\s*concat\s*\(\s*slice\s*\(\s*abi\.encodeWithSignature\s*\("),
        "matched_revert_windows": count(r"\brevert_bytes\s*\(\s*match_bytes\s*\("),
        "decoded_revert_strings": count(r"\brevert Error\s*\("),
        "copies": count(r"\b(?:mcopy|calldatacopy|codecopy|returndatacopy|extcodecopy)\s*\("),
        "memory_windows": len(MEMORY.findall(code)),
        "cell_windows": count(r"\bcell\s*\["),
        "word_at": count(r"\bword_at\s*\("),
        "byte_captures": count(r"^\s*bytes\d+\s*="),
        "byte_builder_loops": count(r"^\s*for \(i\d+ = 0; i\d+ < wordCount\d+; i\d+ \+= 1\) \{"),
        "storage_word_snapshots": count(r"\bstorage_words_at\s*\("),
        "max_line_length": max(map(len, text.splitlines()), default=0),
        "raw_return": count(r"\breturn_bytes\s*\(\s*memory\s*\["),
        "raw_revert": count(r"\brevert_bytes\s*\(\s*(?:match_bytes\s*\(\s*)?memory\s*\["),
        "raw_hash": count(r"\bkeccak256\s*\(\s*memory\s*\["),
        "loop_tail_reads": count(r"^\s*v\d+ = lastWord\d+$"),
        "overlay_slices": count(r"\boverlay_slice\s*\("),
        "returndata_tuple_bindings": count(
            r"\(\s*[^(),\n]+\s*,\s*returndata\d+\s*\)\s*=\s*" + CALL_NAME + r"\s*\("),
        "returndata_slices": count(r"\breturn_data_slice\s*\("),
        "returndata_prefixes": count(r"\bprefix\s*\(\s*returndata\d+\s*,"),
        "returndata_lengths": count(r"\blength\s*\(\s*returndata\d+\s*\)"),
        "region_names": len(set(re.findall(r"\bregion\d+_\d+_\d+\b", code))),
    }
    calls = [call_fields(code, match.end() - 1) for match in CALL.finditer(code)]
    metrics.update({
        "calls": len(calls), "call_input_offsets": 0, "call_input_sizes": 0,
        "call_legacy_raw_input": 0, "call_legacy_zero_input": 0,
        "call_input_data": 0, "call_input_data_empty": 0,
        "call_input_data_memory": 0, "call_input_data_memory_windows": 0,
        "call_input_data_without_memory": 0, "call_raw_input": 0,
        "call_guarded_output_buffer": 0, "call_cursor_frame": 0,
        "call_input_unclassified": 0, "call_mixed_input_notation": 0,
        "call_output_offsets": 0, "call_output_sizes": 0,
    })
    cursor_frames = set(re.findall(r"\bframe(\d+) = memory\.cursorFrame\(", code))
    for fields in calls:
        legacy = "input_offset" in fields and "input_size" in fields
        has_data = "input_data" in fields
        windows = len(MEMORY.findall(fields.get("input_data", "")))
        metrics["call_input_offsets"] += "input_offset" in fields
        metrics["call_input_sizes"] += "input_size" in fields
        metrics["call_legacy_raw_input"] += legacy
        metrics["call_legacy_zero_input"] += legacy and re.fullmatch(
            r"(?:0+|0[xX]0+)", fields["input_size"].strip()) is not None
        metrics["call_input_data"] += has_data
        metrics["call_input_data_empty"] += fields.get("input_data", "").strip() == "empty"
        metrics["call_input_data_memory"] += windows > 0
        metrics["call_input_data_memory_windows"] += windows
        metrics["call_input_data_without_memory"] += has_data and windows == 0
        operand = fields.get("input_data", "")
        metrics["call_guarded_output_buffer"] += bool(re.search(r"\boutput\d+\.read\(", operand))
        frame = re.fullmatch(r"frame(\d+)\.data", operand.strip())
        metrics["call_cursor_frame"] += bool(frame and frame[1] in cursor_frames)
        metrics["call_raw_input"] += legacy or windows > 0
        metrics["call_input_unclassified"] += not (legacy or has_data)
        metrics["call_mixed_input_notation"] += has_data and (
            "input_offset" in fields or "input_size" in fields)
        metrics["call_output_offsets"] += "output_offset" in fields
        metrics["call_output_sizes"] += "output_size" in fields
    return metrics


def sample(binary, fixture, cwd, version, repetition, view, profile, save_outputs):
    command = [str(binary), "--reading-context", profile]
    command.append("--source-order" if view == "source" else "--reading")
    command += ["--file", str(fixture)]
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as errors:
        start = time.perf_counter()
        process = subprocess.Popen(command, cwd=cwd, stdin=subprocess.DEVNULL,
                                   stdout=output, stderr=errors)
        try:
            _, status, usage = os.wait4(process.pid, 0)
        except BaseException:
            process.kill()
            process.wait()
            raise
        process.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter() - start
        errors.seek(0)
        stderr = errors.read().decode("utf-8", errors="replace")
        if process.returncode:
            raise RuntimeError(f"{version}/{fixture.stem}/{view}/{profile}: "
                               f"exit {process.returncode}: {stderr}")
        output.seek(0)
        raw = output.read()
    result = {
        "version": version, "fixture": fixture.stem, "view": view, "profile": profile,
        "repetition": repetition, "command": command, "seconds": elapsed,
        "user_cpu_seconds": usage.ru_utime, "system_cpu_seconds": usage.ru_stime,
        # macOS reports bytes; Linux and the other supported Unix hosts use KiB.
        "peak_rss_bytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
        "output_sha256": hashlib.sha256(raw).hexdigest(),
        **visible_metrics(raw.decode("utf-8")),
    }
    if stderr:
        result["stderr"] = stderr
    if save_outputs is not None:
        path = save_outputs / f"{fixture.stem}-{view}-{profile}-{version}-{repetition}.txt"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        result["output_file"] = str(path)
    return result


def summarize(samples):
    keys = list(dict.fromkeys((s["fixture"], s["view"], s["profile"], s["version"])
                              for s in samples))
    summary = []
    metric_names = visible_metrics("").keys()
    for fixture, view, profile, version in keys:
        rows = [s for s in samples if (s["fixture"], s["view"], s["profile"], s["version"])
                == (fixture, view, profile, version)]
        if len({s["output_sha256"] for s in rows}) != 1:
            raise RuntimeError(f"output changed across repetitions: {fixture}/{view}/{profile}/{version}")
        summary.append({
            "fixture": fixture, "view": view, "profile": profile, "version": version,
            "samples": len(rows), "output_sha256": rows[0]["output_sha256"],
            **{"median_" + field: statistics.median(s[field] for s in rows)
               for field in ("seconds", "user_cpu_seconds", "system_cpu_seconds", "peak_rss_bytes")},
            **{field: rows[0][field] for field in metric_names},
        })
    return summary


def compare(summary):
    by_key = {(s["fixture"], s["view"], s["profile"], s["version"]): s for s in summary}
    comparisons = []
    for fixture, view, profile in dict.fromkeys(key[:3] for key in by_key):
        baseline = by_key.get((fixture, view, profile, "baseline"))
        candidate = by_key.get((fixture, view, profile, "candidate"))
        if baseline is None or candidate is None:
            continue
        comparisons.append({
            "fixture": fixture, "view": view, "profile": profile,
            "candidate_minus_baseline": {field: candidate[field] - baseline[field]
                                          for field in visible_metrics("")},
            "median_seconds_ratio": candidate["median_seconds"] / baseline["median_seconds"],
            "median_peak_rss_bytes_ratio": (candidate["median_peak_rss_bytes"] /
                                            baseline["median_peak_rss_bytes"]
                                            if baseline["median_peak_rss_bytes"] else None),
        })
    return comparisons


def save_report(path, report):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--baseline-revision", help="optional provenance label, not a build verification")
    parser.add_argument("--candidate-revision", help="optional provenance label, not a build verification")
    parser.add_argument("--fixtures", type=Path, nargs="+", help="default: checked-in weth9 and router02")
    parser.add_argument("--views", nargs="+", choices=("structured", "source"), default=["structured", "source"])
    parser.add_argument("--profiles", nargs="+", choices=("evm64", "unrestricted"), default=["evm64", "unrestricted"])
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--save-outputs", type=Path, help="save each complete stdout alongside its hash")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not hasattr(os, "wait4") or args.rounds < 1:
        parser.error("requires Unix wait4 and a positive number of rounds")
    root = Path(__file__).resolve().parents[1]
    versions = [("baseline", args.baseline.resolve()), ("candidate", args.candidate.resolve())]
    fixtures = [path.resolve() for path in (args.fixtures or
                [root / "Tests" / "Fixtures" / (name + ".hex") for name in ("weth9", "router02")])]
    if len({path.stem for path in fixtures}) != len(fixtures):
        parser.error("fixture stems must be unique")
    for _, binary in versions:
        if not binary.is_file() or not os.access(binary, os.X_OK):
            parser.error(f"binary is not executable: {binary}")
    for fixture in fixtures:
        if not fixture.is_file():
            parser.error(f"fixture does not exist: {fixture}")
    views, profiles = list(dict.fromkeys(args.views)), list(dict.fromkeys(args.profiles))
    binary_hashes = {name: digest(path) for name, path in versions}
    fixture_hashes = {path.stem: digest(path) for path in fixtures}
    report = {
        "schema_version": 2, "complete": False,
        "metadata": {
            "platform": platform.platform(), "logical_cpus": os.cpu_count(),
            "started_at_utc": datetime.now(timezone.utc).isoformat(), "cwd": str(root),
            "rounds": args.rounds, "views": views, "profiles": profiles,
            "binary_paths": {name: str(path) for name, path in versions},
            "binary_sha256": binary_hashes,
            "revision_labels": {"baseline": args.baseline_revision, "candidate": args.candidate_revision},
            "fixture_paths": {path.stem: str(path) for path in fixtures},
            "fixture_sha256": fixture_hashes,
        },
        "metric_notes": METRIC_NOTES, "samples": [], "summary": [], "comparisons": [],
    }
    output = args.output.resolve()
    save_outputs = args.save_outputs.resolve() if args.save_outputs else None
    save_report(output, report)
    try:
        for fixture in fixtures:
            for view in views:
                for profile in profiles:
                    for repetition in range(args.rounds):
                        # Alternate order within each comparable case.
                        for version, binary in versions[::1 if repetition % 2 == 0 else -1]:
                            result = sample(binary, fixture, root, version, repetition, view, profile, save_outputs)
                            report["samples"].append(result)
                            save_report(output, report)
                            print(json.dumps(result), flush=True)
        if binary_hashes != {name: digest(path) for name, path in versions}:
            raise RuntimeError("a binary changed during the benchmark")
        if fixture_hashes != {path.stem: digest(path) for path in fixtures}:
            raise RuntimeError("a fixture changed during the benchmark")
        report["summary"] = summarize(report["samples"])
        report["comparisons"] = compare(report["summary"])
        report["complete"] = True
    except BaseException as error:
        report["error"] = f"{type(error).__name__}: {error}"
        save_report(output, report)
        raise
    save_report(output, report)
    print(json.dumps({"summary": report["summary"], "comparisons": report["comparisons"]}, indent=2))


if __name__ == "__main__":
    main()
