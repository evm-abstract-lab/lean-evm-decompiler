"""Check selector comparisons in supplied runtime files with EELS.

After lake build, run with Python 3.12 and ethereum-execution==2.20.0.
A candidate needs both a matching and a nonmatching observation at a
source EQ mapped to its exact comparison. A different dispatcher shape,
an unreachable arm or the bounded prefix can leave it unconfirmed.
When a global miss branches away earlier, nonmatchingBySelector records
which neighboring input instead witnessed a miss at the same EQ.
"""

import argparse
import json
import subprocess
from importlib.metadata import version
from pathlib import Path

from ethereum.trace import OpEnd, OpStart, set_evm_trace

from compare_call_windows import invoke


CLI = Path(__file__).resolve().parents[1] / ".lake/build/bin/decompile"


class EndOfPrefix(Exception):
    """The observations needed from this local execution have been collected."""


def equalities(code, key, sites):
    """Record the EQ inputs and actual stack result in the outer frame."""
    if not sites:
        return {}
    found = {}
    pending = None
    count = 0

    def trace(evm, event):
        nonlocal count, pending
        if evm.message.depth != 0:
            return
        if isinstance(event, OpStart):
            count += 1
            if count > 12000:
                raise EndOfPrefix
            if event.op.value == 0x14 and int(evm.pc) in sites and len(evm.stack) >= 2:
                pending = int(evm.pc), tuple(map(int, evm.stack[-2:]))
        if isinstance(event, OpEnd) and pending is not None:
            pc, operands = pending
            pending = None
            result = int(evm.stack[-1])
            found.setdefault(pc, []).append((*operands, result))
            if result or len(found) == len(sites):
                raise EndOfPrefix

    old = set_evm_trace(trace)
    try:
        invoke(code, 2_000_000, data=key.to_bytes(4, "big") + bytes(224))
    except EndOfPrefix:
        pass
    finally:
        set_evm_trace(old)
    return found


def compare(packet):
    """Use the same source PC to witness the two input values."""
    code = bytes.fromhex(packet["source"].removeprefix("0x"))
    rows = packet["formal"]["certificate"]["rows"]
    links = [
        (m, rows[m["step"]]["pc"])
        for m in packet["mapping"]
        if rows[m["step"]]["opcode"] == 0x14
    ]
    candidates = {}
    for item in packet["layouts"]:
        key = int(item["selector"], 16)
        if key in candidates:
            raise ValueError(f"duplicate selector {key:#010x}")
        candidates[key] = {
            pc
            for m, pc in links
            if m["readingStart"]
            <= item["readingStart"]
            < item["readingEnd"]
            <= m["readingEnd"]
            and code[pc] == 0x14
        }
    other = next(i for i in range(2**32) if i not in candidates)
    rejected = equalities(code, other, set().union(*candidates.values()))
    sites = {}
    alternate = {}
    for key, pcs in candidates.items():
        selected = equalities(code, key, pcs)
        hit = {pc for pc in pcs if (key, key, 1) in selected.get(pc, [])}

        def witnesses(value, actual):
            return sorted(
                pc for pc in hit
                if any(
                    z == 0 and {x, y} == {value, key} for x, y, z in actual.get(pc, [])
                )
            )

        selector = f"0x{key:08x}"
        found = witnesses(other, rejected)
        # A search tree can send the global control input down another
        # branch. Try the two adjacent values. Keep the same PC and
        # require both real operands and a zero result there.
        if hit and not found:
            for near in (key + 1, key - 1):
                if not 0 <= near < 2**32 or near == other or near in candidates:
                    continue
                found = witnesses(near, equalities(code, near, hit))
                if found:
                    alternate[selector] = f"0x{near:08x}"
                    break
        sites[selector] = found
    result = {
        "codeHash": packet["sourceKeccak256"],
        "nonmatching": f"0x{other:08x}",
        "sites": sites,
    }
    if alternate:
        result["nonmatchingBySelector"] = alternate
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "files", type=Path, nargs="+", help="local runtime bytecode in hex"
    )
    args = parser.parse_args()
    if version("ethereum-execution") != "2.20.0":
        parser.error("use ethereum-execution==2.20.0")
    results = []
    for path in args.files:
        packet = json.loads(
            subprocess.check_output([CLI, "--artifact", "--file", path])
        )
        if packet["formal"]["status"] != "certified" or not packet["layouts"]:
            parser.error(f"{path} has no published selector layouts")
        results.append(compare(packet))
    all_sites = [pcs for r in results for pcs in r["sites"].values()]
    print(
        json.dumps(
            {
                "version": version("ethereum-execution"),
                "comparisons": len(all_sites),
                "matched": sum(bool(pcs) for pcs in all_sites),
                "results": results,
            },
            indent=2,
        )
    )
    if not all(all_sites):
        raise SystemExit("Some selector comparisons could not be confirmed")


if __name__ == "__main__":
    main()
