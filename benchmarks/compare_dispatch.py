"""Check jumps and code tables against two Lean projections and local EELS.

Build with lake build decompile dispatch_replay. Run this file in Python
3.12 with ethereum-execution==2.20.0. The programs and messages are synthetic.
No network, live account state or callable external service is involved.
"""

import argparse
import csv
import hashlib
import json
import re
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from importlib.metadata import version
from pathlib import Path

from ethereum.forks.osaka.vm.exceptions import InvalidJumpDestError, OutOfGasError, Revert
from ethereum.trace import OpStart, set_evm_trace

from compare_call_windows import invoke

ROOT = Path(__file__).resolve().parents[1]
BINS = ROOT / ".lake/build/bin"
PROFILES = ("evm64", "unrestricted")
GAS = range(109)


def scaled(width, branch, wrap=False):
    """The start of a PUSH2 operand at 165 looks like a destination."""
    base = 2**256 - 27 if wrap else 5
    prefix = bytes.fromhex(("602035" if branch else "") + "5f3560051b")
    first = prefix + bytes([0x5F + width]) + base.to_bytes(width, "big")
    code = bytearray(248)
    prefix = first + bytes.fromhex("01575f5ffd" if branch else "0156")
    code[:len(prefix)] = prefix
    for pc in range(49, 94):
        if pc % 32 != 5:
            code[pc] = 0x5B
    for pc, word in [(101, 7), (133, 42)]:
        code[pc:pc + 9] = bytes.fromhex(f"5b60{word:02x}5f5260205ff3")
    code[164:167] = bytes.fromhex("615bab")
    code[197:201] = bytes.fromhex("5b5f5ffd")
    code[229:231] = bytes.fromhex("5b00")
    return bytes(code)


def aligned(shift, trim):
    """Right-align a record before reading its first two bytes."""
    width = 1 << shift
    arms = [bytes.fromhex(f"5b60{i:02x}5f5260205ff3") for i in range(12)]
    code = b"".join(arms) + bytes.fromhex("5b00") * 36
    prefix = bytes.fromhex(f"5f35603f1660{shift:02x}1b61")
    action = bytes.fromhex(f"0160{width:02x}9060{32-width:02x}395f5160{8*(width-2):02x}1c61ffff1656")
    first = len(prefix) + 2 + len(action)
    table = b"".join(
        (first + len(arms[0]) * (i % len(arms))).to_bytes(2, "big") + bytes(width - 2)
        for i in range(64)
    )
    return prefix + (first + len(code)).to_bytes(2, "big") + action + code + table[:len(table) - trim]


def copied(length, offset, shift, trim):
    """Make both the copied suffix and the untouched destination observable."""
    stride = 1 << shift
    prior = b"\x7f" + b"\xab" * 32 + bytes([0x60, offset, 0x52])
    prefix = prior + bytes.fromhex(f"5f3560f81c60{shift:02x}1b61")
    action = bytes.fromhex(f"0160{length:02x}9060{offset:02x}3960{offset:02x}5160f01c56")
    arm = bytes.fromhex(f"5b60{max(length, 32):02x}60{offset:02x}f3")
    first = len(prefix) + 2 + len(action)
    start = first + len(arm) * 35
    table = b"".join(
        (first + len(arm) * (i % 35)).to_bytes(2, "big") +
        bytes(((i + 3) * 37 + j) % 256 for j in range(stride - 2))
        for i in range(256)
    )
    return prefix + start.to_bytes(2, "big") + action + arm * 35 + table[:len(table) - trim]


def programs():
    for width in range(1, 33):
        for branch, kind in [(False, "base"), (True, "taken")]:
            yield f"{kind}{width:02d}", scaled(width, branch)
    for branch, kind in [(False, "base"), (True, "taken")]:
        yield kind + "Wrap", scaled(32, branch, wrap=True)
    for shift in range(1, 6):
        for trim in (0, (1 << shift) - 1):
            yield f"slab{shift}t{trim}", aligned(shift, trim)
    for length, dst, shift, trim in [
        (2, 7, 1, 0), (3, 7, 2, 1), (4, 7, 2, 0), (8, 7, 3, 0), (8, 7, 3, 7),
        (8, 34, 3, 4), (16, 33, 4, 0), (31, 7, 5, 31), (32, 7, 5, 0),
        (33, 7, 5, 0), (64, 9, 3, 0),
    ]:
        yield f"copy{length}d{dst}s{shift}t{trim}", copied(length, dst, shift, trim)


def expected(case, raw, key, flag):
    if case.startswith("copy"):
        length, _, shift, trim = map(int, re.fullmatch(r"copy(\d+)d(\d+)s(\d+)t(\d+)", case).groups())
        start = len(raw) + trim - 256 * (1 << shift)
        pos = start + key * (1 << shift)
        record = raw[pos:pos + length].ljust(length, b"\0")
        if trim == (1 << shift) - 1 and key == 255:
            assert record[:2] == bytes(2)
            return "invalid_target", b""
        assert int.from_bytes(record[:2], "big") == start - (35 - key % 35) * 6
        return "return", record.ljust(32, b"\xab")
    if case.startswith("slab"):
        if key == 63 and not case.endswith("t0"):
            return "invalid_target", b""
        return "return", (key % 12).to_bytes(32, "big")
    if not flag:
        return "revert", b""
    base = -27 if case.endswith("Wrap") else 5
    target = (base + 32 * key) % 2**256
    if target in (101, 133):
        return "return", (7 if target == 101 else 42).to_bytes(32, "big")
    if target == 197:
        return "revert", b""
    if target == 229:
        return "stop", b""
    return "invalid_target", b""


def observe(raw, arg, flag, gas):
    ops = []

    def trace(frame, event):
        if isinstance(event, OpStart):
            pc = int(frame.pc)
            assert frame.message.depth == 0 and event.op.value == raw[pc]
            ops.append((pc, int(frame.gas_left)))

    data = arg.to_bytes(32, "big") + flag.to_bytes(32, "big")
    previous = set_evm_trace(trace)
    try:
        frame = invoke(raw, gas, data=data)
    finally:
        set_evm_trace(previous)
    if not frame.error:
        kind = "return" if frame.output else "stop"
    elif isinstance(frame.error, InvalidJumpDestError):
        kind = "invalid_target"
    elif isinstance(frame.error, OutOfGasError):
        kind = "oog"
    elif isinstance(frame.error, Revert):
        kind = "revert"
    else:
        raise AssertionError(type(frame.error))
    pc, before = ops[-1]
    return kind, pc, before, int(frame.gas_left), bytes(frame.output)


def export(root, case, raw):
    cli = BINS / "decompile"
    source = raw.hex()
    for mode in PROFILES:
        base = root / f"{case}_{mode}"
        data = subprocess.check_output([cli, "--artifact", "--reading-context", mode, source])
        packet = json.loads(data)
        formal = packet["formal"]
        assert packet["source"] == "0x" + source and formal["status"] == "certified"
        certificate = formal["certificate"]
        assert certificate["profile"] == mode
        assert {m["step"] for m in packet["mapping"]} == set(range(len(certificate["rows"])))
        size = len(formal["text"].encode())
        visible = len(formal["reading"].encode())
        for m in packet["mapping"]:
            assert 0 <= m["start"] < m["end"] <= size
            assert 0 <= m["readingStart"] < m["readingEnd"] <= visible
        same = formal["reading"], formal["text"].split("\n", 1)[1], certificate["rows"]
        if mode == PROFILES[0]:
            first = same
        else:
            assert same == first
        path = base.with_suffix(".json")
        path.write_bytes(data)
        base.with_suffix(".hex").write_text(source)
        doc = base.with_suffix(".evm")
        doc.write_text(formal["text"])
        assert subprocess.check_output([cli, "verify-text", doc, "--source", source]).startswith(b"verified:")
        exact = subprocess.check_output([cli, "verify-exact", path, "--source", source, "--reading-context", mode])
        assert exact == f"verified: exact artifact ({mode}, certified)\n".encode()
        assert json.loads(subprocess.check_output([cli, "verify", path, "--source", source])) == dict(
            behavior="certified", hir=True, identity=True, layouts="replayed",
            mapping="replayed", mismatches=[], ok=True, wholeTextParsed=True,
        )


def check(item):
    name, raw = item
    keys = list(range(10)) + [31, 255, 2**251-1, 2**251, 2**251+3, 2**251+4, 2**255+5, 2**256-1]
    if name.startswith("copy"):
        keys = range(256)
    elif name.startswith("slab"):
        keys = range(64)
    flags = (0, 1) if name.startswith("taken") else (1,)
    counts = Counter()
    differences = Counter()
    with tempfile.TemporaryDirectory(prefix="dispatch-replay-") as folder:
        root = Path(folder)
        export(root, name, raw)
        with (root / "results.csv").open("w+") as stream:
            subprocess.run([BINS / "dispatch_replay", root, name], stdout=stream, check=True)
            stream.seek(0)
            rows = csv.DictReader(stream)
            observed = {}
            for profile in PROFILES:
                for key in keys:
                    for flag in flags:
                        target, output = expected(name, raw, key, flag)
                        for gas in GAS:
                            row = next(rows)
                            assert row.pop("file") == name + "_" + profile
                            point = key, flag, gas
                            assert (int(row["value"]), int(row["flag"]), int(row["gas"])) == point
                            if profile == "unrestricted":
                                assert row == observed.pop(point), (name, point)
                                continue
                            observed[point] = row
                            arg = key << 248 if name.startswith("copy") else key
                            status, pc, before, balance, returned = observe(raw, arg, flag, gas)
                            assert (status, pc, returned.hex()) == (row["outcome"], int(row["pc"]), row["output"]), (name, point)
                            assert row["reportedWords"] == row["sourceWords"], (name, point)
                            if status in ("invalid_target", "oog"):
                                # EELS zeroes remaining gas on an exception. The pinned
                                # machine records the balance at the faulting instruction.
                                assert balance == 0 and before == int(row["left"]), (name, point)
                                if before:
                                    differences[status] += 1
                            else:
                                assert balance == int(row["left"]), (name, point)
                            if gas == GAS[-1] or status != "oog":
                                assert (status, returned) == (target, output), (name, point)
                            counts[status] += 1
            assert next(rows, None) is None and not observed
    return counts, differences


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    if not __debug__ or version("ethereum-execution") != "2.20.0":
        parser.error("Use EELS 2.20.0 with assertions enabled")
    suite = dict(programs())
    assert len(suite) == 87
    if args.names:
        missing = set(args.names) - suite.keys()
        if missing:
            parser.error(f"Unknown cases {sorted(missing)}")
        suite = {name: suite[name] for name in args.names}
    counts, differences = Counter(), Counter()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for result, delta in pool.map(check, suite.items()):
            counts.update(result)
            differences.update(delta)
    inputs = sum(counts.values())
    if not args.names:
        assert inputs == 570942
    print(json.dumps(dict(
        cases=len(suite), artifacts=len(suite) * 2, eelsInputs=inputs, leanInputs=2 * inputs,
        counts=counts, exceptionalBalanceDifferences=differences,
        sourceSha256=hashlib.sha256(b"".join(hashlib.sha256(code).digest() for code in suite.values())).hexdigest(),
    ), indent=2))


if __name__ == "__main__":
    main()
