"""Exercise the native CLI, JSON serialization, byte offsets and replay reports.

Lean covers the producer's semantic contract. These checks cover the bytes
delivered through each input mode and the coordinates consumed by the viewer.
"""
import copy
import json
import re
import select
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/decompile"
PINS = {p["name"]: p["rev"] for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
HEADER = "evm-lang osaka message evm64\n"
SUM = "60296001015f5260205ff3"


def cli(*args, code=0, stdin=None):
    result = subprocess.run([BIN, *args], input=stdin, capture_output=True)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout


def artifact(source, profile=None):
    args = [] if profile is None else ["--reading-context", profile]
    data = json.loads(cli("--artifact", *args, source))
    assert set(data) == {"versions", "source", "sourceKeccak256", "formal",
                         "hir", "disassembly", "mapping", "layouts"}
    assert data["versions"]["schema"] == "evm-decompiler-artifact"
    assert data["versions"]["producer"] == "lean-evm-decompiler"
    for key, package in [("language", "lean_evm_lang"), ("base", "lean_evm_decompiler_base"),
                         ("ir", "lean_evm_ir"), ("model", "evm_semantics")]:
        assert data["versions"][key] == PINS[package], (key, data["versions"][key])
    if data["formal"]["status"] == "certified":
        for view in ("text", "reading"):
            assert not re.search(r"evm\.(?:mload|mstore8?|mcopy|msize|\w+copy|\w+\.memory)\(",
                                 data["formal"][view])
    assert data["source"] == data["hir"]["source"] == "0x" + source
    return data


def verify(path, data, code=0, source=None):
    path.write_text(json.dumps(data), encoding="utf-8")
    args = [] if source is None else ["--source", source]
    report = json.loads(cli("verify", path, *args, code=code))
    assert report["ok"] == (code == 0), report
    return report


def verify_text(path, source, text, code=0):
    # Preserve CR, LF and the exact end of the document.
    path.write_bytes(text.encode("utf-8"))
    cli("verify-text", path, "--source", source, code=code)


def check_stream():
    # Stream framing and JSON escaping are outside the Lean theorem for
    # commandPair. Include a malformed line, a failed recovery, an empty
    # runtime, and a final record with no LF. Errors stay local to a row.
    code = "5f3560e01c631234567881186018576004355f5260205ff35b5f5ffd"
    raw = (SUM + "\r\nxx\n54\n\n0x" + code + "\n" + SUM).encode()
    for flags in ([], ["--reading-context", "unrestricted"]):
        sequential = cli("batch-lang", *flags, stdin=raw)
        for jobs in ("1", "2", "9"):
            assert cli("batch-lang", "--jobs", jobs, *flags, stdin=raw) == sequential
        records = [json.loads(line) for line in sequential.splitlines()]
        assert [r["index"] for r in records] == list(range(6))
        assert [r["status"] for r in records] == [
            "certified", "invalid-input", "hir-only", "certified", "certified", "certified"]
        for failed in records[1:3]:
            assert "text" not in failed and "reading" not in failed and failed["reason"]
        for index, source in [(0, SUM), (3, "0x"), (4, code)]:
            record = records[index]
            assert record["text"].encode() == cli("--formal", *flags, source)
            assert record["reading"].encode() + b"\n" == cli(*flags, source)
        assert records[5] == {**records[0], "index": 5}
    assert cli("batch-lang", stdin=b"") == b""
    cli("batch-lang", "--reading-context", "unknown", code=2)
    cli("batch-lang", "--ir", code=2)
    for flags in (["--jobs"], ["--jobs", "0"], ["--jobs", "2.5"], ["--jobs", "2", "--jobs", "3"],
                  ["--reading-context", "evm64", "--reading-context", "unrestricted"]):
        cli("batch-lang", *flags, code=2)

    # An ordered writer must drain a single finished line before EOF.
    # Then put a slow record before short ones and cross the queue bound.
    command = ["batch-lang", "--reading-context", "unrestricted"]
    runtime = (Path(__file__).parent / "Fixtures/weth9.hex").read_bytes().strip()
    tail = runtime + b"\n" + raw
    expected = cli(*command, stdin=b"00\n" + tail)
    with subprocess.Popen([BIN, *command, "--jobs", "3"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as stream:
        try:
            stream.stdin.write(b"00\n")
            stream.stdin.flush()
            assert select.select([stream.stdout], [], [], 10)[0], "waiting for a second request"
            first = stream.stdout.readline()
            assert first == expected.splitlines(keepends=True)[0]
            rest, err = stream.communicate(tail, timeout=30)
            assert stream.returncode == 0 and not err and first + rest == expected
        finally:
            if stream.poll() is None:
                stream.kill()


def check_exports(path):
    data = artifact(SUM)
    formal = data["formal"]
    text = formal["text"]
    reading = formal["reading"]
    assert reading == "return pack_bytes<uint256>((1 + 41))"
    assert text == HEADER + "@gas(3, 3, 3, 2, memory(3, 0, 32, 0), 3, 2, 0) " + reading
    assert verify(path, data, source=SUM)["behavior"] == "certified"
    document = path.with_suffix(".evm")
    bytecode = path.with_suffix(".hex")
    bytecode.write_text("0x" + SUM + "\n", encoding="ascii")
    for flags, expected in [([], reading + "\n"), (["--formal"], text)]:
        raw = expected.encode("utf-8")
        assert cli(*flags, SUM) == raw
        assert cli(*flags, "--file", bytecode) == raw
        assert cli(*flags, "--stdin", stdin=SUM.encode()) == raw
    for flags in ([], ["--formal"], ["--artifact"]):
        assert cli(*flags, "--reading-context", "evm64", SUM) == cli(*flags, SUM)
        assert cli(*flags, "--reading-context", "unknown", SUM, code=2) == b""
        assert cli(*flags, "--stats", SUM, code=2) == b""
    assert data["versions"]["entryGasLimitExclusive"] == str(2**64)
    assert data["versions"]["memoryEndLimitExclusive"] == str(2**42)
    for sample in [SUM, "345f5260205ff3", "608060405260043610600c57005b00"]:
        raw = json.loads(cli("--artifact", "--reading-context", "unrestricted", sample))
        assert raw["versions"]["profile"] == "unrestricted"
        assert raw["versions"]["entryGasLimitExclusive"] is None
        assert raw["versions"]["memoryEndLimitExclusive"] is None
        assert verify(path, raw, source=sample)["ok"]
        unlimited = raw["formal"]["text"]
        assert unlimited.startswith("evm-lang osaka message unrestricted\n")
        assert cli("--formal", "--reading-context", "unrestricted", sample).decode() == unlimited
        assert raw["formal"]["reading"] == artifact(sample)["formal"]["reading"]
        verify_text(document, sample, unlimited)
        verify_text(document, sample, unlimited.replace("unrestricted", "bogus"), 1)
        raw["versions"]["profile"] = "evm64"
        verify(path, raw, 1, sample)
    verify_text(document, SUM, text)
    cli("verify-text", document, code=2)
    verify_text(document, "00", text, 1)
    # Verification binds the producer's exact spelling. Even an equivalent
    # constant or a different source with the same visible result fails.
    for changed in [reading, HEADER + reading, text + "\n", text.replace("\n", "\r\n"),
                    text.replace("(1 + 41)", "42"), text.replace("41", "40"),
                    text.replace("return", "revert"), text.replace("uint256", "uint248"),
                    text.replace("memory(3, 0, 32, 0), ", "", 1),
                    text.replace("2, memory(3", "3, memory(2"),
                    text.replace("memory(3, 0, 32, 0)", "6")]:
        assert changed != text
        verify_text(document, SUM, changed, 1)

    source = "60205f205f5260205ff3"
    charged = "5f50" + source
    plain = artifact(source)["formal"]
    extra = artifact(charged)["formal"]
    assert plain["reading"] == extra["reading"] == "return evm.keccak256(bytes.zeros(32))"
    assert plain["text"] == HEADER + "@gas(3, 2, memory(30, 0, 32, 6), 2, 3, 3, 2, 0) " + plain["reading"]
    assert extra["text"] == plain["text"].replace("@gas(", "@gas(2, 2, ")
    verify_text(document, source, plain["text"])
    verify_text(document, charged, extra["text"])
    verify_text(document, charged, plain["text"], 1)
    verify_text(document, source, extra["text"], 1)


def check_mapping(data):
    """Check each projection against the actual UTF-8 wire bytes."""
    formal = data["formal"]
    assert set(formal) == {"status", "reading", "text", "certificate"}
    cert = formal["certificate"]
    assert cert["kind"] == "linear"
    assert cert["source"] == data["source"]
    for key in ("profile", "fork", "model"):
        assert cert[key] == data["versions"][key]
    rows = cert["rows"]
    raw = bytes.fromhex(data["source"][2:])
    instructions = {row["pc"]: row for row in data["disassembly"]}
    assert [row["pc"] for row in rows] == list(instructions)
    text = formal["text"].encode()
    reading = formal["reading"].encode()
    mapping = data["mapping"]
    assert len({loc["id"] for loc in mapping}) == len(mapping)

    # Account for repeated costs separately. A range token commits both
    # the exact charge and the new extent, which affects the next price.
    resources = sorted((m for m in mapping if m["role"] == "resource"), key=lambda m: m["step"])
    assert len(resources) == len(rows)
    prefix = (HEADER + "@gas(").encode()
    words = 0
    tokens = payment_spans(formal["text"])
    for i, (loc, row) in enumerate(zip(resources, rows)):
        pc = row["pc"]
        assert row["opcode"] == raw[pc] and row["width"] == instructions[pc]["end"] - pc
        if i:
            prefix += b", "
        assert loc["step"] == i and loc["start"] == len(prefix)
        fee = tokens[loc["start"], loc["end"]]
        if fee.isdigit():
            assert fee == str(row["gas"])
        else:
            op = row["opcode"]
            base, *offsets, length, rate = map(int, re.findall(r"\d+", fee))
            assert fee.startswith("ranges(" if op == 0x5e else "memory(")
            assert len(offsets) == (2 if op == 0x5e else 1)
            assert (base, rate) == {0x51: (3, 0), 0x52: (3, 0), 0x53: (3, 0),
                                    0x20: (30, 6), 0x5e: (3, 3), 0xf3: (0, 0), 0xfd: (0, 0)}[op]
            if op in (0x51, 0x52, 0x53):
                assert length == (1 if op == 0x53 else 32)
            end = (max(offsets) + length + 31) // 32
            assert length and end > words
            expansion = 3 * (end - words) + end**2 // 512 - words**2 // 512
            assert row["gas"] == base + expansion + rate * ((length + 31) // 32)
            words = end
        prefix += fee.encode()
        assert loc["end"] == len(prefix)
        assert (loc["readingStart"], loc["readingEnd"]) == (0, len(reading))
        [origin] = loc["origins"]
        assert origin["kind"] == "gas-checkpoint" and origin["pc"] == pc
    prefix += b") "
    assert text == prefix + reading

    [statement] = [loc for loc in mapping if loc["role"] == "statement"]
    assert (statement["readingStart"], statement["readingEnd"]) == (0, len(reading))
    for loc in mapping:
        assert loc["precision"] == ("conservative" if loc["role"] == "value" else "direct")
        if loc["role"] != "resource":
            lo, hi = loc["readingStart"], loc["readingEnd"]
            assert 0 <= lo < hi <= len(reading)
            assert (loc["start"], loc["end"]) == (len(prefix) + lo, len(prefix) + hi)
            assert text[loc["start"]:loc["end"]] == reading[lo:hi]
            assert loc["step"] == len(rows) - 1
            assert any(o["kind"] == "operation" and o["pc"] == rows[-1]["pc"]
                       for o in loc["origins"])
        for origin in loc["origins"]:
            pc = origin["pc"]
            ins = instructions[pc]
            assert origin["hirIndex"] == pc < len(data["hir"]["statements"])
            assert pc <= origin["start"] < origin["end"] <= ins["end"] <= len(raw)
            if origin["kind"] == "immediate":
                assert origin["start"] == pc + 1 and origin["end"] == ins["end"]
            else:
                assert origin["start"] == pc and origin["end"] == pc + 1


def check_origins(path):
    # MCOPY reads all three original writers even where the destination
    # overlaps the source. A subsequent MLOAD retains the earlier writer.
    cases = [
        ("00", "stop", {}),
        ("5f5000", "stop", {}),
        ("5f5ff3", 'return hex""', {}),
        ("602060205f5e60205ff3", 'return hex"' + "00" * 32 + '"', {}),
        ("60205ff3", 'return hex"' + "00" * 32 + '"', {}),
        ("60015f5260205ff3", "return pack_bytes<uint256>(1)", {}),
        ("602a5f5260205ffd", "revert pack_bytes<uint256>(42)", {}),
        ("60115f526022601f536002601ef3", 'return pack_bytes<bytes1, uint8>(hex"00", 34)', {}),
        ("60026003015f5360015ff3", "return pack_bytes<uint8>((3 + 2))",
         {"immediate": {0, 2}, "computed-value": {4}, "memory-writer": {6}}),
        ("60015f536002600153600360025360035f60015e60045ff3",
         "return pack_bytes<uint8, uint8, uint8, uint8>(1, 1, 2, 3)",
         {"memory-writer": {3, 8, 13}, "memory-copy": {19}}),
        ("602a5f525f5160205260206020f3", "return pack_bytes<uint256>(42)",
         {"memory-writer": {3, 8}, "memory-reader": {5}}),
        ("60615f5360015f205f5260205ff3", "return evm.keccak256(pack_bytes<uint8>(97))",
         {"memory-writer": {3, 9}, "keccak": {7}}),
    ]
    for source, expected, dependencies in cases:
        data = artifact(source)
        assert data["formal"]["status"] == "certified", (source, data["formal"])
        assert data["formal"]["reading"] == expected, (source, data["formal"])
        assert verify(path, data, source=source)["mapping"] == "replayed"
        check_mapping(data)
        values = [loc for loc in data["mapping"] if loc["role"] == "value"]
        if expected == "stop":
            assert not values
            continue
        [value] = values
        expr = data["formal"]["text"].encode()[value["start"]:value["end"]]
        assert expr.decode() == expected.split(" ", 1)[1], (source, expr)
        for kind, required in dependencies.items():
            actual = {o["pc"] for o in value["origins"] if o["kind"] == kind}
            assert required <= actual, (source, kind, required, actual)


def check_tampering(path):
    original = artifact(SUM)
    assert verify(path, original, 1, source="00")["identity"] is False
    for change in ("reading", "text", "junk", "source", "profile", "certificate", "gas", "revision"):
        bad = copy.deepcopy(original)
        formal = bad["formal"]
        if change in ("reading", "text"):
            formal[change] = formal[change].replace("return", "revert")
        elif change == "junk":
            formal["text"] += "\nunparsed"
        elif change == "source":
            bad["source"] = "0x602a5f5260205ff3"
        elif change == "profile":
            formal["certificate"]["profile"] = "unrestricted"
        elif change == "certificate":
            formal["certificate"]["source"] = "0x00"
        elif change == "gas":
            # Updating both the text and the corresponding certificate row
            # cannot authorize a different charge for the same source.
            formal["text"] = formal["text"].replace("memory(3, 0, 32, 0)", "memory(2, 0, 32, 0)")
            formal["certificate"]["rows"][4]["gas"] = 5
        else:
            bad["versions"]["language"] = "other"
        report = verify(path, bad, 1)
        assert report["behavior"] == "rejected", (change, report)
        if change == "junk":
            assert report["wholeTextParsed"] is False
        if change in ("text", "reading"):
            # A different valid file may still parse. Native diagnostics
            # must distinguish syntax from this exact source binding.
            assert report["wholeTextParsed"] is True

    # Navigation is checked independently of the unchanged formal document.
    for change in ("pc", "precision", "readingStart", "start", "step", "disassembly", "hir"):
        bad = copy.deepcopy(original)
        value = next(loc for loc in bad["mapping"] if loc["role"] == "value")
        if change == "pc":
            value["origins"][0]["pc"] = 9000
        elif change == "precision":
            value["precision"] = "direct"
        elif change == "disassembly":
            bad["disassembly"][0]["end"] += 1
        elif change == "hir":
            bad["hir"]["statements"][0]["baseGas"] += 1
        else:
            value[change] = 0
        report = verify(path, bad, 1)
        assert report["behavior"] == "certified" and report["mapping"] == "rejected"
        assert report["mismatches"] == [change if change in ("disassembly", "hir") else "mapping"]


def check_exact_artifact(path):
    # Cover binary file IO, the actual command routing, and the difference
    # between replaying a parsed JSON value and matching stdout exactly.
    cases = [(SUM, 'evm64', 'certified'), ('', 'evm64', 'certified'),
             ('f1', 'evm64', 'hir-only'), ('54', 'unrestricted', 'hir-only'),
             (SUM, 'unrestricted', 'certified')]
    for source, profile, status in cases:
        flags = ['--reading-context', profile]
        data = cli('--artifact', *flags, source)
        assert data.endswith(b'}\n') and data.count(b'\n') == 1
        assert json.loads(data)['formal']['status'] == status
        path.write_bytes(data)
        command = ['verify-exact', path, '--source', source]
        report = f'verified: exact artifact ({profile}, {status})\n'.encode()
        assert cli(*command, *flags) == report
        if profile == 'evm64':
            assert cli(*command) == report
        else:
            assert cli(*command, code=1) == b''
        assert cli('verify-exact', path, '--source', '00', *flags, code=1) == b''
        for stale in [data[:-1], data+b'\n', b'\xff'+data[1:]]:
            path.write_bytes(stale)
            assert cli(*command, *flags, code=1) == b''
        reformatted = json.dumps(json.loads(data), indent=2).encode()
        path.write_bytes(reformatted)
        assert cli(*command, *flags, code=1) == b''
        assert json.loads(cli('verify', path, '--source', source))['ok']
    cli('verify-exact', path, code=2)
    cli('verify-exact', path, '--source', '0', code=2)
    cli('verify-exact', path, '--source', SUM, '--reading-context', 'bad', code=2)


def check_unsupported(path):
    for src, pc, reason in [("f1", 0, "underflow"), ("54", 0, "underflow"),
                            # A large unknown switch still needs the HIR diagnostic.
                            ("5f3556" + "5b"*129, 2, "unresolved jump")]:
        data = artifact(src)
        formal = data["formal"]
        assert formal["status"] == "hir-only" and formal["guard"] is None
        assert {"reading", "text", "certificate"}.isdisjoint(formal)
        assert formal["pc"] == pc and reason in formal["reason"]
        assert data["mapping"] == []
        assert verify(path, data)["behavior"] == "hir-only"
        # Neither projection may silently substitute an unverified listing.
        assert cli(src, code=1) == cli("--formal", src, code=1) == b""
    short = artifact("61ab")["disassembly"]
    assert short[0]["bytes"] == "0x61ab" and short[0]["end"] == 2 and short[0]["immediate"] == "0xab"


def groups(text):
    """Read prices by position, keeping each memory or exponent call intact."""
    raw = text.encode()
    item = re.compile(rb"[0-9]+|[a-z_]+\([^()]*\)")
    for header in re.finditer(rb"@gas\(", raw):
        at = header.end()
        spans = {}
        while True:
            match = item.match(raw, at)
            assert match is not None, raw[at:at+40]
            spans[match.span()] = match[0].decode()
            at = match.end()
            if raw[at:at+2] == b") ":
                break
            assert raw[at:at+2] == b", "
            at += 2
        yield header.start(), spans


def payment_spans(text):
    return {pos: cost for _, prices in groups(text) for pos, cost in prices.items()}


def fixture_price(source, rows, step):
    """Read the operand from the fixture, independently of its printed price."""
    row = rows[step]
    charge = row["gas"]
    if row["opcode"] == 0x0a:
        # The power uses the second load even after expression joining.
        assert source == "5f355f3560020a5f5260205ff3" and step == 5 and charge == 10
        return "exponent(10, x1)"
    if row["opcode"] == 0x20:
        # Push 32, push zero, hash. The separate dynamic price belongs
        # to the hash, even when its value has moved to the return.
        assert source == "345f5260205f205f5260205ff3" and step == 5 and charge == 30
        return "memory(30, 0, 32, 6)"
    if row["opcode"] == 0x51:
        # A forwarded load has no expression, but keeps the entire memory price.
        offset = {"345f525f515f5260205ff3": 0, "336000526040516040510160205260406000f3": 64}[source]
    elif row["opcode"] == 0x52:
        # These fixtures push the store offset just before the write.
        push = rows[step - 1]
        assert 0x5f <= push["opcode"] <= 0x7f and push["pc"] + push["width"] == row["pc"]
        offset = int.from_bytes(bytes.fromhex(source)[push["pc"] + 1:row["pc"]], "big")
    else:
        return str(charge)
    return f"memory({charge}, {offset}, 32, 0)"


def image_inputs(data):
    # A byte argument may be the last result of the immediately preceding
    # invocation. Establish the predecessor in both byte projections, even
    # in a chain of three calls. A scalar call also starts with xN.
    doc = data["formal"]
    text, view = doc["text"].encode(), doc["reading"].encode()
    defs = doc["certificate"]["functions"]
    uses = [(fn, site) for fn in defs for site in fn["calls"]]
    ends = {(s["end"], s["readingEnd"]): (fn, s) for fn, s in uses}
    images, successor, results = {}, {}, {}

    def header(fn):
        return text[:fn["body"]["start"]].splitlines()[-2]

    def assigned(fn, site):
        full = text[text.rfind(b"\n", 0, site["start"]) + 1:site["start"]]
        visible = view[view.rfind(b"\n", 0, site["readingStart"]) + 1:site["readingStart"]]
        assert full == visible
        result = header(fn).split(b") -> ")[1]
        if result == b"bytes {":
            assert full.strip() == b"buffer ="
            return None
        assert re.fullmatch(rb"\((?:uint256, )+bytes\) \{", result)
        slots = re.fullmatch(rb" *let \(([^)]+)\) = ", full)[1]
        if b".." in slots:
            lo, hi = re.fullmatch(rb"x(\d+)\.\.x(\d+)", slots).groups()
            assert int(hi) - int(lo) == result.count(b", ")
            return b"x" + hi
        assert re.fullmatch(rb"(?:x\d+, )+x\d+", slots)
        assert slots.count(b", ") == result.count(b", ")
        return slots.split(b", ")[-1]

    for fn, site in uses:
        if site["start"] < defs[-1]["body"]["end"] or b"(x0: bytes" not in header(fn):
            continue
        actual = view[site["readingStart"]:site["readingEnd"]]
        if not (arg := re.match(rb"f\d+\((x\d+), ", actual)):
            continue
        mark = f"f{fn['id']}(".encode()
        assert actual.startswith(mark)
        raw = text[site["start"]:site["end"]]
        rest = actual[len(mark):]
        assert raw.startswith(mark) and raw.endswith(rest)
        assert re.fullmatch(rb"(?:@gas\((?:[^()\n]|\([^()\n]*\))*\) )+", raw[len(mark):-len(rest)])
        before = text.rfind(b"\n", 0, site["start"]) - 1
        prior = view.rfind(b"\n", 0, site["readingStart"]) - 1
        assert text[before:before + 2] == view[prior:prior + 2] == b";\n"
        producer, prev = ends[before, prior]
        assert assigned(producer, prev) == arg[1]
        assert prev["start"] not in successor
        successor[prev["start"]] = site["start"]
        images[site["start"]] = arg[1]
        results[site["start"]] = assigned(fn, site)

    for _, site in uses:
        output = results.get(site["start"])
        if output is None:
            continue
        if site["start"] in successor:
            assert output == images[successor[site["start"]]]
        else:
            update = rb";\n *buffer = " + output + rb";"
            assert re.match(update, text[site["end"]:])
            assert re.match(update, view[site["readingEnd"]:])
    return images


def check_overlay_handoffs(temp):
    # Check the actual copy/store price and both statement spans. MCOPY
    # reads the installed bytes again, so it must retain the assignment.
    for op, count in ((0x37, 9), (0x52, 10), (0x5e, 9)):
        source = "335f52"
        for i in range(count):
            source += {0x37: "345f5f35", 0x52: f"60{45+i:02x}5f35", 0x5e: f"3460{32+i:02x}5f35"}[op]
            for n in range(6):
                source += f"8060{32*(n+1):02x}52"
                if n < 5:
                    source += f"60{3+n:02x}01"
            source += f"{op:02x}60a05fa0"
        source += "00"
        data = artifact(source)
        doc = data["formal"]
        assert doc["status"] == "certified"
        [helper] = doc["certificate"]["functions"]
        assert len(helper["calls"]) == count
        rows = doc["certificate"]["rows"]
        assert len({m["step"] for m in data["mapping"]}) == len(rows)
        text, view = doc["text"], doc["reading"]
        for i, use in enumerate(helper["calls"]):
            line = view[view.rfind("\n", 0, use["readingStart"]) + 1:use["readingStart"]]
            dest, image = re.fullmatch(r"let \((x\d+), (x\d+)\) = ", line).groups()
            if op == 0x37:
                value = "slice_zero_padded(evm.calldata(), 0, x1)"
                price = f"memory(3, {dest}, x1, 3)"
            elif op == 0x52:
                value = f"pack_bytes<uint256>({45+i})"
                price = f"memory(3, {dest}, 32, 0)"
            else:
                value = f"slice_zero_padded(buffer, {32+i}, x1)"
                price = f"ranges(3, {dest}, {32+i}, x1, 3)"
            kept = f"buffer = {image};\n" if op == 0x5e else ""
            base = "buffer" if kept else image
            statement = f"buffer = overlay({base}, {dest}, {value})"
            prefix = ";\n" + kept
            prices = "@gas(" + ("" if kept else "3, 3, memory(3, 192, 32, 0), ") + price + ") "
            assert text[use["end"]:].startswith(prefix + prices + statement + ";")
            assert view[use["readingEnd"]:].startswith(prefix + statement + ";")
            [link] = [m for m in data["mapping"] if m["role"] == "statement"
                      and m["readingStart"] == use["readingEnd"] + len(prefix)]
            assert rows[link["step"]]["opcode"] == op
            assert link["start"] == use["end"] + len(prefix) + len(prices)
            assert text[link["start"]:link["end"]] == view[link["readingStart"]:link["readingEnd"]] == statement
        verify_text(temp / "overlay.evm", source, text)
        if op != 0x5e:
            stale = text.replace(statement, statement.replace("overlay(" + image, "overlay(buffer"), 1)
            assert stale != text
            verify_text(temp / "overlay.evm", source, stale, 1)


def check_image_inputs(temp):
    # The language proof covers execution. Check the externally visible
    # coordinates for an image-only consumer and a multi-result consumer.
    for live in (False, True):
        source = "335f52"
        for _ in range(3):
            source += "3460105f35"
            for i in range(3):
                source += f"8060{32*(i+1):02x}5260{3+i:02x}01"
            start = len(source) // 2
            tail = "578051825260209001906020019091602090039161" + f"{start:04x}56"
            source += f"5b6020831061{start+8+len(tail)//2:04x}" + tail
            source += "5b5f555050" if live else "5b505050"
        source += "60405ff3"
        data = artifact(source)
        doc = data["formal"]
        assert doc["status"] == "certified"
        [first, second] = doc["certificate"]["functions"]
        links = image_inputs(data)
        assert len(links) == len(first["calls"]) == len(second["calls"]) == 3
        assert set(links) == {u["start"] for u in second["calls"]}
        assert doc["reading"].count("buffer = f1(") == (0 if live else 3)
        assert len(re.findall(r"^buffer = x\d+;", doc["reading"], re.M)) == (3 if live else 0)
        assert len({m["step"] for m in data["mapping"]}) == len(doc["certificate"]["rows"])
        for site in second["calls"]:
            ref = links[site["start"]].decode()
            call = doc["reading"][site["readingStart"]:site["readingEnd"]]
            assert re.fullmatch(r"f1\(" + ref + r", \(5 \+ x\d+\), 16, x\d+\)", call)
            fees = [m for m in data["mapping"] if m["role"] == "resource"
                    and site["start"] <= m["start"] < site["end"]]
            assert fees and all(doc["reading"][f["readingStart"]:f["readingEnd"]] == ref for f in fees)
        path = temp / "image.evm"
        verify_text(path, source, doc["text"])
        use = second["calls"][0]
        raw = doc["text"][use["start"]:use["end"]]
        wrong = raw.replace(") " + links[use["start"]].decode() + ", ", ") buffer, ", 1)
        assert wrong != raw
        verify_text(path, source, doc["text"].replace(raw, wrong, 1), 1)


def check_shared_indices(data, expected, k, handoffs=None):
    # The source loop carries one word. Its helper also carries the
    # current image. Check all repetitions against native byte offsets.
    doc = data["formal"]
    text, view = doc["text"], doc["reading"]
    rows = doc["certificate"]["rows"]
    helpers = [fn for fn in doc["certificate"]["functions"]
               if view[fn["body"]["readingStart"]:fn["body"]["readingEnd"]].startswith(f"mut (x{k+1}, x{k}) = ")]
    assert sorted(len(fn["calls"]) for fn in helpers) == expected
    for fn in helpers:
        body = fn["body"]
        raw = text[body["start"]:body["end"]]
        code = view[body["readingStart"]:body["readingEnd"]]
        assert code.startswith(f"mut (x{k+1}, x{k}) = (x0, 0);") and "buffer" not in code
        advance = f"(x{k} + 32)" if k == 3 else f"(32 + x{k})"
        assert code.endswith(f"x{k} = {advance};\n    x{k+1} = x{k+5}\n  }};\n  x{k+1}")
        assert "continue" not in code and "break" not in code
        if k == 3:
            assert "slice_zero_padded(x4, (128 + x3), 32)" in code
        inside = [m for m in data["mapping"] if body["start"] <= m["start"] < body["end"]]
        for opcode, role, word in [(0x5b, "statement", "while "), (0x57, "statement", f"(x{k} < x1)"),
                                   (0x51, "value", f"slice_zero_padded(x{k+1},"),
                                   (0x52, "statement", f"overlay(x{k+1},")]:
            links = [m for m in inside if m["role"] == role and rows[m["step"]]["opcode"] == opcode]
            assert len(links) == len({m["step"] for m in links}) == len(fn["calls"])
            for m in links:
                assert word in text[m["start"]:m["end"]]
                assert word in view[m["readingStart"]:m["readingEnd"]]
        assert raw.index(f"memory(3, x{k+2}, 32, 0)") < raw.index(f"memory(3, x{k+4}, 32, 0)")
        # The comparisons pay on every test. The back edge pays only
        # on the taken body, at the step itself, before image assignment.
        jumps = [m for m in inside if m["role"] == "resource" and rows[m["step"]]["opcode"] == 0x56]
        assert len(jumps) == len({m["step"] for m in jumps}) == len(fn["calls"])
        for charge in jumps:
            assert text[charge["start"]:charge["end"]] == "8"
            assert view[charge["readingStart"]:charge["readingEnd"]] == advance
        assert raw.index("while @gas(") < raw.index(f"x{k} = @gas(") < raw.index(f"x{k+1} = x{k+5}")
        for m in fn["calls"]:
            args = view[m["readingStart"]:m["readingEnd"]]
            assert view[:m["readingStart"]].endswith("buffer = ")
            image = (handoffs or {}).get(m["start"], b"buffer").decode()
            assert re.fullmatch(r"f" + str(fn["id"]) + r"\(" + image + r", x\d+" * (k - 1) + r"\)", args)
            call = text[m["start"]:m["end"]]
            assert call.startswith(f"f{fn['id']}(@gas(") and call.endswith(") " + args[args.index("(") + 1:])
    return helpers


def check_copy_window(temp):
    # The middle destination and size are constants. A different final
    # bill at just one occurrence must leave all three lengths outside.
    for different in (False, True):
        code = "335f52"
        for i in range(3):
            code += "60336083" if i == 1 else "345f35"
            code += "81816004358050"
            start = len(code) // 2
            tail = f"578051825260209001906020019091602090039161{start:04x}56"
            code += f"5b6020831061{start+8+len(tail)//2:04x}" + tail
            code += "5b80518252815160030181528051821883525050509001604051"
            if different and i == 2:
                code += "8050"
            code += "8082038082a090a050"
        code += "00"
        data = artifact(code)
        doc = data["formal"]
        assert doc["status"] == "certified"
        [fn] = doc["certificate"]["functions"]
        assert len(fn["calls"]) == 3
        text = doc["text"]
        node = fn["body"]
        helper = text[node["start"]:node["end"]]
        assert "memory(3, 64, 32, 0)" in helper
        if different:
            assert helper.endswith("(x17, x16)")
            assert "@gas(3, 3, 3) (182 - x22)" in text
            assert "@gas(3, 2, 3, 3, 3) ((x26 + x27) - x36)" in text
        else:
            assert helper.endswith("let x18 = @gas(3, 3, 3) ((x3 + x2) - x17);\n  (x17, x18, x16)")
            assert "f0(buffer, x15, 131, 51)" in doc["reading"]
            wrong = text.replace("((x3 + x2) - x17)", "((x3 + x1) - x17)", 1)
            verify_text(temp / "copy-window.evm", code, wrong, 1)
        verify_text(temp / "copy-window.evm", code, text)


def check_word_loops(temp):
    # Keep both operand orders for each cursor. A source from calldata
    # tests the caller argument independently of the in-loop increment.
    def push(pc):
        return f"61{pc:04x}"

    def program(src_first, dst_first, live, change=False):
        code = "335f52"
        for i in range(9):
            code += "3460105f3560209001"  # calldata word plus 32
            start = len(code) // 2
            left = src_first != (change and i == 8)
            after = ("57805182526020" + ("90" if left else "") + "01906020" +
                     ("90" if dst_first else "") + "0190916020900391" + push(start) + "56")
            code += "5b60208310" + push(start + 8 + len(after) // 2) + after
            code += "5b5f555050" if live else "5b505050"
        return code + "60405ff3"

    for a, b in ((False, False), (True, False), (False, True), (True, True)):
        source = program(a, b, True, change=True)
        data = artifact(source)
        doc = data["formal"]
        assert doc["status"] == "certified"
        [copy] = [item for item in doc["certificate"]["functions"]
                  if "while (x6 >= 32)" in doc["reading"][
                      item["body"]["readingStart"]:item["body"]["readingEnd"]]]
        assert len(copy["calls"]) == 8
        view = doc["reading"]
        assert view.count("evm.sstore(") == 9
        assert view.count("loop ->") == view.count("while (x6 >= 32)") == 1
        first = "x4 + 32" if a else "32 + x4"
        second = "x5 + 32" if b else "32 + x5"
        assert f"x4 = ({first});\n    x5 = ({second});\n    x6 = (x6 - 32)" in view
        assert "  };\n  (x4, x5, x6, x11)\n}" in view
        assert f'f{copy["id"]}(buffer, (x2 + 32), 16, x1)' in view
        assert set(range(len(doc["certificate"]["rows"]))) == {m["step"] for m in data["mapping"]}
        verify_text(temp / "copy-order.evm", source, doc["text"])
        verify_text(temp / "copy-order.evm", source, doc["text"].replace(first, first.replace("32", "31"), 1), 1)

    # Every continuation ignores both cursors and the remaining size.
    # The caller may now install the bytes without a temporary tuple.
    source = program(True, False, False)
    data = artifact(source)
    doc = data["formal"]
    assert doc["status"] == "certified"
    [copy] = doc["certificate"]["functions"]
    assert len(copy["calls"]) == 9
    assert doc["reading"].count("buffer = f0(buffer, ") == 9
    assert doc["reading"].startswith(
        "fn f0(x0: bytes, x1: uint256, x2: uint256, x3: uint256) -> bytes {")
    assert "x4 = (x4 + 32);\n    x5 = (32 + x5);\n    x6 = (x6 - 32)" in doc["reading"]
    assert "  x11\n}" in doc["reading"]
    assert set(range(len(doc["certificate"]["rows"]))) == {m["step"] for m in data["mapping"]}
    verify_text(temp / "copy-image.evm", source, doc["text"])
    verify_text(temp / "copy-image.evm", source, doc["text"].replace("  x11\n}", "  x0\n}"), 1)


def check_loop_recheck_sites(temp):
    # Entering the loop proves the repeated check succeeds. The disassembly
    # retains the whole failure arm, including both pushes before REVERT.
    # Inverting the second guard makes that arm reachable again.
    for inverted, source in [
        (False, "5f3560203581525f5b8151811015610025578151811061001d575f5ffd5b600101610008565b505000"),
        (True, "5f3560203581525f5b815181101561002657815181101561001e575f5ffd5b600101610008565b505000"),
    ]:
        data = artifact(source)
        doc = data["formal"]
        assert doc["status"] == "certified" and "while " in doc["reading"]
        assert ("revert " in doc["reading"]) == inverted
        rows, links = doc["certificate"]["rows"], data["mapping"]
        fail = 26 + int(inverted)
        fault = [r for r in data["disassembly"] if fail <= r["pc"] < fail + 3]
        assert [r["name"] for r in fault] == ["PUSH0", "PUSH0", "REVERT"]
        expected = [r["pc"] for r in data["disassembly"] if inverted or r not in fault]
        assert [r["pc"] for r in rows] == expected
        assert {m["step"] for m in links} == set(range(len(rows)))
        if not inverted:
            # Two source reads and two jumps share one displayed predicate.
            # All four charges remain distinct and in physical order.
            fees = []
            for pcs, role, price in [((10, 19), "value", "memory(3, x0, 32, 0)"),
                                     ((17, 25), "statement", "10")]:
                hits = [m for m in links if rows[m["step"]]["pc"] in pcs]
                spans = [m for m in hits if m["role"] == role]
                assert sorted(rows[m["step"]]["pc"] for m in spans) == list(pcs)
                assert len({(m["readingStart"], m["readingEnd"]) for m in spans}) == 1
                charges = [m for m in hits if m["role"] == "resource"]
                assert sorted(rows[m["step"]]["pc"] for m in charges) == list(pcs)
                assert all(doc["text"][m["start"]:m["end"]] == price for m in charges)
                fees.extend(charges)
            fees.sort(key=lambda m: m["step"])
            assert all(a["end"] < b["start"] for a, b in zip(fees, fees[1:]))
        verify_text(temp / "loop-recheck.evm", source, doc["text"])


def check_overlapping_loop(temp):
    # Sixteen-byte overlap requires a fresh read on every visit. One
    # differing increment at the last use cannot share the same code.
    def push(addr):
        return f"61{addr:04x}"

    def program(live=()):
        code = "335f52"
        for i in range(10):
            code += "3460105f5f"
            header = len(code) // 2
            step = "20" if i < 9 else "1f"
            code += ("5b83811015" + push(header + 27) + "57808201518184015260" + step +
                     "81019050" + push(header) + "565b")
            code += "5f55505050" if i in live else "50505050"
        return code + "60405ff3"

    code = program()
    data = artifact(code)
    doc = data["formal"]
    assert doc["status"] == "certified"
    [helper] = [f for f in doc["certificate"]["functions"] if "while " in
                doc["reading"][f["body"]["readingStart"]:f["body"]["readingEnd"]]]
    assert len(helper["calls"]) == 9 and doc["reading"].count("loop ->") == 1
    assert doc["reading"].count("while (x2 < x1)") == 1
    assert "x2 = (x2 + 32);\n    x3 = x6\n  };\n  x3\n}" in doc["reading"]
    assert doc["reading"].count("buffer = f0(buffer, ") == 9
    raw = doc["text"]
    assert "slice_zero_padded(x3, x2, 32)" in raw and "(16 + x2)" in raw
    assert set(range(len(doc["certificate"]["rows"]))) == {m["step"] for m in data["mapping"]}
    verify_text(temp / "overlap.evm", code, raw)
    for old, new in [("slice_zero_padded(x3,", "slice_zero_padded(x0,"), ("(16 + x2)", "(15 + x2)"),
                     ("(x2 + 32)", "(x2 + 31)"), ("memory(3, x5, 32, 0)", "memory(3, x2, 32, 0)"),
                     ("(x2 < x1)", "(x2 > x1)"), ("x3 = x6", "x3 = x4")]:
        assert old in raw
        verify_text(temp / "overlap.evm", code, raw.replace(old, new, 1), 1)

    # Storing even one final index forces a two-result declaration.
    # Exercise both a nested binding and reuse of an available name.
    for live, names in [([0], [2]), ([1, 3], [4, 9]), (range(10), None)]:
        code = program(live)
        data = artifact(code)
        doc = data["formal"]
        assert doc["status"] == "certified"
        view = doc["reading"]
        assert view.startswith("fn f0(x0: bytes, x1: uint256) -> (uint256, bytes) {")
        assert "while (x2 < x1)" in view and "x3 = x6\n  };\n  (x2, x3)\n}" in view
        assert len(doc["certificate"]["functions"][0]["calls"]) == 9
        assert view.count("let (_, ") == 9 - sum(i < 9 for i in live)
        assert view.count("evm.sstore(") == len(live)
        for n in names or []:
            assert f"evm.sstore(0, x{n});" in view
        if live == [0]:
            assert "let x2 = {\n  let (x3, x4) = f0(buffer, x1);" in view
        elif live == [1, 3]:
            assert "let (x4, x2)" not in view  # x2 already names the first image
            assert "let (x9, x5) = f0(buffer, x8);\nbuffer = x5;" in view
        assert set(range(len(doc["certificate"]["rows"]))) == {m["step"] for m in data["mapping"]}
        verify_text(temp / "index.evm", code, doc["text"])


def check_adjacent_words(path):
    # Both original writers need a distinct visible field and their
    # own dynamic checkpoint inside the one emitted assignment.
    source = "600b5f52601660205260405fa000"
    for profile in ("evm64", "unrestricted"):
        data = artifact(source, profile)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        assert "abi.packed_store<uint256, uint256>(buffer, 0, 11, 32, 22)" in doc["reading"]
        values, fees = [], []
        for pc, offset, word in [(3, 0, "11"), (8, 32, "22")]:
            parts = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]
            [fee] = [m for m in parts if m["role"] == "resource"]
            [value] = [m for m in parts if m["role"] == "value"]
            assert doc["text"][fee["start"]:fee["end"]] == f"memory(3, {offset}, 32, 0)"
            assert doc["text"][value["start"]:value["end"]] == word
            assert doc["reading"][value["readingStart"]:value["readingEnd"]] == word
            fees.append(fee)
            values.append(value)
        assert fees[0]["end"] < fees[1]["start"] < values[0]["start"] < values[1]["start"]
        assert verify(path, data, source=source)["mapping"] == "replayed"
        values[0]["readingStart"] = values[1]["readingStart"]
        values[0]["readingEnd"] = values[1]["readingEnd"]
        assert verify(path, data, 1, source)["mapping"] == "rejected"
        altered = doc["text"].replace("memory(3, 32, 32, 0)", "memory(3, 0, 32, 0)", 1)
        verify_text(path.with_suffix(".evm"), source, altered, code=1)

    # A gap, a one-byte overlap, an intermediate read from an unknown
    # address and a log observing only the first store all stay explicit.
    for code in ("345f55600b5f526016601f5260405fa000", "345f55600b5f52601660215260405fa000",
                 "345f55600b5f52345160205260405fa000", "345f55600b5f5260205fa0601660205260405fa000"):
        body = artifact(code)["formal"]["reading"]
        assert body.count("buffer = overlay(") == 2 and "abi.packed_store" not in body


def check_storage_loop_sites(path, source, original):
    # The proof covers every returning iteration. These checks cover
    # the emitted names, the two projections and the PC-to-meter links.
    def spans(packet, pc, role):
        doc = packet["formal"]
        rows = doc["certificate"]["rows"]
        return [(doc["text"][m["start"]:m["end"]], doc["reading"][m["readingStart"]:m["readingEnd"]])
                for m in packet["mapping"] if m["role"] == role and rows[m["step"]]["pc"] == pc]

    def check(packet, slot, pc, protected):
        code = packet["formal"]["reading"]
        names = re.search(r"let (x\d+) = storage\.bytes_length\(evm\.sload\(" + str(slot) +
                          r"\)\);\s+let (x\d+) = \(96 \+ abi\.dynamic_size\(\1\)\);", code)
        assert names, slot
        length, cursor = names.groups()
        assert spans(packet, pc, "value") == [(cursor, cursor)]
        assert [fee for fee, _ in spans(packet, pc, "resource")] == ["memory(3, 64, 32, 0)"]
        if protected:
            for read in [pc + 14, pc + 23]:
                assert spans(packet, read, "value") == [(length, length)]
                assert [fee for fee, _ in spans(packet, read, "resource")] == ["memory(3, 96, 32, 0)"]
        else:
            [(_, load)] = spans(packet, pc + 14, "value")
            assert load == "unpack_bytes<uint256>(slice_zero_padded(buffer, 96, 32))"

    # The two getters use distinct SLOAD sites. Moving just one loop
    # back by a byte permits overwriting the last byte of its length.
    check(original, 0, 207, True)
    check(original, 1, 760, True)
    cut = 2 * 1297
    assert source[cut - 2:cut + 4] == "602001"
    for stride in (31, 33):
        edited = source[:cut] + f"{stride:02x}" + source[cut + 2:]
        packet = artifact(edited, "unrestricted")
        check(packet, 0, 207, stride >= 32)
        check(packet, 1, 760, True)
        assert verify(path, packet, source=edited)["mapping"] == "replayed"


def check_counter_updates(temp):
    # Check the native file spelling, byte ranges and CLI replay. The
    # simulation theorems cover the loop itself and every gas balance.
    source = "5f5b60016040510381101561001957805f55600101610001565b5000"
    for profile in ("evm64", "unrestricted"):
        data = artifact(source, profile)
        doc = data["formal"]
        text, view = doc["text"], doc["reading"]
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        assert "while (x1 < (abi.cursor(buffer) - 1)) {" in view
        assert "let " not in view and "continue" not in view and "break" not in view
        assert "while @gas(1) @gas(3, 3, memory(3, 64, 32, 0)) @gas(3, 3, 3, 3, 3, 10) " in text
        assert "@gas(3, 3, 3, 8) x1 = (1 + x1)" in text
        positions = {(rows[m["step"]]["pc"], m["role"]): m for m in data["mapping"]}
        for pc, role, token in [
            (6, "value", "abi.cursor(buffer)"),
            (7, "value", "(abi.cursor(buffer) - 1)"),
            (14, "statement", "(x1 < (abi.cursor(buffer) - 1))"),
            (17, "statement", "evm.sstore(0, x1)"),
            (20, "value", "(1 + x1)"),
        ]:
            m = positions[pc, role]
            assert view[m["readingStart"]:m["readingEnd"]] == token
            assert text[m["start"]:m["end"]] == token
        back = positions[24, "resource"]
        assert text[back["start"]:back["end"]] == "8"
        assert view[back["readingStart"]:back["readingEnd"]] == "x1 = (1 + x1)"
        path = temp / "counter.evm"
        verify_text(path, source, text)
        for before, after in [("x1 <", "x1 >="), ("64, 32", "65, 32"),
                              ("3, 8) x1", "3, 7) x1"), ("(1 + x1)", "(2 + x1)")]:
            assert text.count(before) == 1
            verify_text(path, source, text.replace(before, after), 1)

    # A test with a direct bound also loses its temporary. The second
    # program explicitly consumes its exit index and keeps a value loop.
    prefix = "345f5b8181101561001257600101610002565b"
    dead = artifact(prefix + "505000")["formal"]["reading"]
    assert "while (x2 < x0) {\n    x2 = (1 + x2)\n  }" in dead
    used = artifact(prefix + "5f555000")["formal"]["reading"]
    assert "loop -> uint256" in used and "evm.sstore(0, x1)" in used
    assert "while " not in used

    # Both edges return the same number. Even though the caller discards
    # it, the second exit still belongs to this loop and must typecheck.
    early = "345f5b8181101561001a578060051461001a57600101610002565b505000"
    packet = artifact(early)
    doc = packet["formal"]
    assert doc["status"] == "certified"
    assert "loop -> uint256" in doc["reading"] and doc["reading"].count("break x2") == 2
    rows = doc["certificate"]["rows"]
    assert [r["pc"] for r in rows if r["opcode"] == 0x57] == [10, 18]
    verify_text(temp / "early-exit.evm", early, doc["text"])


def check_field_comparisons(temp):
    # These reversed tests keep their intervening price list strictly
    # after the timestamp read and before the comparison.
    for src, op, fees in [
        ("3642811161000b575f5ffd5b5f5500", ">=", "3, 3, 3, 10"),
        ("364281111561000c575f5ffd5b5f5500", "<", "3, 3, 3, 3, 10"),
    ]:
        packet = artifact(src)
        doc = packet["formal"]
        rows = doc["certificate"]["rows"]
        [jump] = [m for m in packet["mapping"] if rows[m["step"]]["opcode"] == 0x57]
        term = f"(evm.timestamp() {op} @gas({fees}) x0)"
        assert doc["text"][jump["start"]:jump["end"]] == term
        assert doc["reading"][jump["readingStart"]:jump["readingEnd"]] == f"(evm.timestamp() {op} x0)"
        verify_text(temp / "field.evm", src, doc["text"])
        shifted = f"(@gas({fees}) evm.timestamp() {op} x0)"
        verify_text(temp / "field.evm", src, doc["text"].replace(term, shifted), 1)

    src = "365b34610015575b6020811015610019575b5f55005b5f5ffd5b5f5ffd"
    packet = artifact(src)
    doc = packet["formal"]
    rows = doc["certificate"]["rows"]
    assert 'if ((evm.callvalue() != 0) || (x0 >= 32)) { revert hex"" };' in doc["reading"]
    assert "evm.callvalue() != @gas(3, 10) 0" in doc["text"]
    assert [r["pc"] for r in rows if r["opcode"] == 0xfd] == [24, 28]
    verify_text(temp / "or.evm", src, doc["text"])
    verify_text(temp / "or.evm", src, doc["text"].replace(" != ", " == "), 1)


def check_combined_guards(temp):
    # The Lean fragments cover every evaluation and gas failure. Check
    # the exact native projections, including the shared rejection, the
    # original PCs and where the conditional prices were serialized.
    zero = "365b341561000b575f5ffd5b6020811015610018575f5ffd5b5f5500"
    swapped = "365b3460011461000d575f5ffd5b602081101561001a575f5ffd5b5f5500"
    for src, literal, fees, gates, exits in (
        (zero, "0", "3, 3, 10", (7, 20), (10, 23)),
        (swapped, "1", "3, 3, 3, 10", (9, 22), (12, 25)),
    ):
        packet = artifact(src)
        doc = packet["formal"]
        rows = doc["certificate"]["rows"]
        sites = {(rows[x["step"]]["pc"], x["role"]): x for x in packet["mapping"]}
        first, second = (sites[pc, "statement"] for pc in gates)
        left = f"(evm.callvalue() == {literal})"
        right = "(x0 >= 32)"
        assert f'if !(({left} && {right})) {{ revert hex"" }};' in doc["reading"]
        assert doc["reading"][first["readingStart"]:first["readingEnd"]] == left
        assert doc["reading"][second["readingStart"]:second["readingEnd"]] == right
        assert doc["text"][first["start"]:first["end"]] == (
            f"(@gas(1) evm.callvalue() == @gas({fees}) {literal})"
        )
        assert doc["text"][first["end"]:second["start"]] == " && @gas(1, 3, 3, 3, 3, 3, 10) "
        for offset, role, token in ((-2, "resource", "2"), (-1, "resource", "2"),
                                    (0, "statement", 'revert hex""')):
            a, b = (sites[pc+offset, role] for pc in exits)
            for prop in ("start", "end", "readingStart", "readingEnd"):
                assert a[prop] == b[prop]
            assert doc["text"][a["start"]:a["end"]] == token
            assert a["step"] < second["step"] < b["step"]
            assert [x["origins"][0]["pc"] for x in (a, b)] == [pc+offset for pc in exits]
        verify_text(temp / "guard.evm", src, doc["text"])
        moved = sites[exits[0]-1, "resource"]
        moved["start"] = sites[exits[0]-2, "resource"]["start"]
        assert verify(temp / "guard.json", packet, 1, src)["mismatches"] == ["mapping"]

    # Here a true condition reaches the common failure.
    opposite = "365b3415610016575b602081101561001a575b5f55005b5f5ffd5b5f5ffd"
    assert 'if ((x1 == 0) || (x0 >= 32)) { revert hex"" };' in artifact(opposite)["formal"]["reading"]

    # The same empty payload can have different prices. A load between
    # the two tests also prevents the direct combination.
    for src in (
        "365b341561000b575f5ffd5b602081101561001a5760006000fd5b5f5500",
        "365b341561000b575f5ffd5b5f5415610016575f5ffd5b5f5500",
    ):
        value = artifact(src)["formal"]["reading"]
        assert value.count('revert hex""') == 2 and " && " not in value


def check_short_circuit_sites(data, first_pc, second_pc, join_pc):
    # The rule for a word join is proved in Lean. The native projections
    # must still distinguish the two tests and each conditional charge.
    f = data["formal"]
    rows = f["certificate"]["rows"]
    locs = {(m["step"], m["role"]): m for m in data["mapping"]}

    def term(m):
        visible = f["reading"][m["readingStart"]:m["readingEnd"]]
        assert visible == f["text"][m["start"]:m["end"]]
        return visible

    seen = bypassed = 0
    for i, r in enumerate(rows):
        if r["pc"] != first_pc:
            continue
        assert r["opcode"] == 0x57
        # WETH also reaches this code with a known caller. Both jumps
        # still have independent charges on the already resolved path.
        if (i, "statement") not in locs:
            assert [rows[k]["pc"] for k in range(i, i+5)] == [1810, 1972, 1973, 1974, 1977]
            for j in (i, i+4):
                fee = locs[j, "resource"]
                assert f["text"][fee["start"]:fee["end"]] == "10"
            bypassed += 1
            continue
        second = i + (40 if first_pc == 1810 else 4)
        exit_step = second + (4 if first_pc == 1810 else 3)
        assert (rows[second]["pc"], rows[exit_step]["pc"]) == (second_pc, join_pc)
        assert rows[exit_step]["opcode"] == 0x57
        first, other, test = locs[i, "statement"], locs[second, "value"], locs[exit_step, "statement"]
        a, b, flag = term(first), term(other), term(test)
        assert re.fullmatch(r"x\d+", flag)
        assert first["end"] <= other["start"] < other["end"] < test["start"]
        if rows[second]["opcode"] == 0x15:
            assert re.fullmatch(r"\(x\d+ == x\d+\)", a)
            assert re.fullmatch(r"\(x\d+ == evm\.not\(0\)\)", b)
            load = locs[second - 2, "value"]
            assert rows[second - 2]["opcode"] == 0x54
            assert term(load).startswith("evm.sload(slot.mapping(slot.mapping(")
            assert first["end"] < load["start"] < load["end"] < other["start"]
            snippet = f["reading"][first["readingStart"]:test["readingEnd"]+1]
            assert snippet.startswith(a + " || {") and snippet.endswith(f"if !({flag})")
            assert snippet.count("evm.sload(") == 1
            assert [o["pc"] for o in other["origins"]] == [1971, 1970]
            assert [o["pc"] for o in test["origins"]] == [1977, 1973]
            start = second - 1
        else:
            assert rows[second]["opcode"] == 0x11
            assert re.fullmatch(r"\(x\d+ > 0\)", a) and re.fullmatch(r"\(x\d+ > 0\)", b)
            assert f["reading"][first["readingEnd"]:other["readingStart"]] == " && "
            start = i + 1
        charges = [locs[j, "resource"] for j in range(start, exit_step)]
        assert all(left["end"] < right["start"] for left, right in zip(charges, charges[1:]))
        for j, charge in enumerate(charges, start):
            assert f["text"][charge["start"]:charge["end"]] == str(rows[j]["gas"])
            assert charge["origins"][0]["pc"] == rows[j]["pc"]
            if j <= second:
                assert f["reading"][charge["readingStart"]:charge["readingEnd"]] == b
        seen += 1
    assert (seen, bypassed) == ((1, 1) if first_pc == 1810 else (8, 0))


def check_storage_lengths(path, weth):
    # Every recovered expression has an independent native source span.
    # No alias is inferred between the two reads of a given slot.
    formal = weth["formal"]
    rows = formal["certificate"]["rows"]
    for pc, name, arity in [
        (1266, "storage.bytes_length", 12), (1318, "storage.bytes_length", 12),
        (2885, "storage.bytes_length", 12), (2937, "storage.bytes_length", 12),
        (1279, "abi.dynamic_size", 9), (2898, "abi.dynamic_size", 9),
    ]:
        hits = [m for m in weth["mapping"] if m["role"] == "value" and rows[m["step"]]["pc"] == pc]
        assert hits
        for loc in hits:
            full = formal["text"][loc["start"]:loc["end"]]
            reading = formal["reading"][loc["readingStart"]:loc["readingEnd"]]
            assert full.startswith(name + "(") and reading.startswith(name + "(")
            if name == "storage.bytes_length":
                key = 0 if pc < 2000 else 1
                assert reading == f"storage.bytes_length(evm.sload({key}))"
                assert re.fullmatch(r"storage\.bytes_length\(@use\(x[0-9]+\)\)", full)
            else:
                assert full == reading
            end = loc["step"] + 1
            assert {o["pc"] for o in loc["origins"]} == {r["pc"] for r in rows[end-arity:end]}

    # Leading zeros in PUSH operands are harmless. A changed constant is not.
    wide = "602a54620000018161000116156300000100020316610002900460005260206000f3"
    actual = artifact(wide)["formal"]
    assert "storage.bytes_length(" in actual["reading"]
    fives = [pos for pos, price in payment_spans(actual["text"]).items() if price == "5"]
    assert len(fives) == 2
    for first, past in fives:
        verify_text(path, wide, actual["text"][:first] + "3" + actual["text"][past:], code=1)
    changed = artifact(wide.replace("6300000100", "6300000200"))["formal"]
    assert changed["status"] == "certified" and "storage.bytes_length(" not in changed["reading"]
    rounded = "600035601f0160208091040260005260206000f3"
    assert "abi.ceil32(" in artifact(rounded)["formal"]["reading"]
    # The mask form also admits a literal 256-bit mask. Clearing four
    # bits would round to a different alignment and must fail this rule.
    for mask in ["601f19", "7f" + "ff"*31 + "e0", "600f19"]:
        code = "600035601f01" + mask + "1660200160005260206000f3"
        shown = artifact(code)["formal"]["reading"]
        assert ("abi.dynamic_size(" in shown) == (mask != "600f19")


def check_dispatcher(path):
    # Both exits have identical spelling. Byte ranges and physical origins
    # must still distinguish taking the jump from falling through.
    prefix = "606060405260043610600d57"
    source = prefix + "005b00"
    data = artifact(source)
    formal = data["formal"]
    assert formal["status"] == "certified", formal
    assert formal["reading"] == ("if (evm.calldatasize() < 4) {\n"
                                "  stop\n} else {\n  stop\n}")
    assert cli(source) == (formal["reading"] + "\n").encode()
    assert cli("--formal", source) == formal["text"].encode()
    verify_text(path.with_suffix(".evm"), source, formal["text"])
    assert verify(path, data, source=source)["mapping"] == "replayed"
    assert formal["certificate"]["kind"] == "guard"
    rows = formal["certificate"]["rows"]
    assert [r["pc"] for r in rows] == [0, 2, 4, 5, 7, 8, 9, 11, 13, 14, 12]
    assert [r["gas"] for r in rows] == [3, 3, 12, 3, 2, 3, 3, 10, 1, 0, 0]
    stops = [loc for loc in data["mapping"]
             if formal["reading"][loc["readingStart"]:loc["readingEnd"]] == "stop"]
    assert len({loc["readingStart"] for loc in stops}) == 2
    assert [[o["pc"] for o in loc["origins"]] for loc in stops] == [[13, 14], [12]]
    for loc in stops:
        assert formal["text"][loc["start"]:loc["end"]] == "stop"
    # These destinations are valid instructions but belong to different arms.
    stops[0]["origins"], stops[1]["origins"] = stops[1]["origins"], stops[0]["origins"]
    assert verify(path, data, 1, source)["mapping"] == "rejected"

    # Replacing a reachable one-byte operation preserves WETH's selector
    # table and leaves an undersupplied creation attempt on one arm.
    weth = (Path(__file__).parent / "Fixtures/weth9.hex").read_text().strip()
    assert weth[1089*2:1090*2] == "34"
    changed_weth = weth[:1089*2] + "f0" + weth[1090*2:]
    real = artifact(weth)
    check_storage_lengths(path.with_suffix(".evm"), real)
    check_short_circuit_sites(real, 1810, 1971, 1977)
    original = real["formal"]["text"]
    changed = original.replace(" || {", " && {", 1)
    assert original != changed
    verify_text(path.with_suffix(".evm"), weth, changed, 1)
    check_storage_loop_sites(path, weth, real)
    check_shared_indices(real, [2], 3)
    assert real["formal"]["status"] == "certified"
    assert "loop" in real["formal"]["reading"] and "evm.sstore" in real["formal"]["reading"]
    assert "cast<address>(" in real["formal"]["reading"]
    assert "buffer.view(" in real["formal"]["reading"]
    assert "overlay(buffer, 64, pack_bytes<uint256>(96))" not in real["formal"]["text"]
    assert "return pack_bytes<uint256>(1)" in real["formal"]["reading"]
    rows = real["formal"]["certificate"]["rows"]
    # Each direct LOG has one writer and a separate exact payment.
    # Contexts can have the same PC, so match by the actual step.
    log_sites = [m for m in real["mapping"] if m["role"] == "statement"
                 and 0xA0 <= rows[m["step"]]["opcode"] <= 0xA4]
    assert len(log_sites) == 7
    for event in log_sites:
        arity = rows[event["step"]]["opcode"] - 0xA0
        name = f"evm.log{arity}("
        [writer] = [m for m in real["mapping"] if m["origins"][0]["kind"] == "word-writer"
                    and m["start"] == event["start"] + len(name)]
        [fee] = [m for m in real["mapping"] if m["step"] == writer["step"] and m["role"] == "resource"]
        assert writer["step"] < event["step"] and rows[writer["step"]]["opcode"] == 0x52
        assert fee["precision"] == "direct" and fee["origins"][0]["pc"] == writer["origins"][0]["pc"]
        assert real["formal"]["text"][fee["start"]:fee["end"]] == "memory(3, 96, 32, 0)"
        for view, left, right in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            field = real["formal"][view][writer[left]:writer[right]]
            assert field.startswith("pack_bytes<uint256>(")
            assert real["formal"][view][event[left]:event[right]].startswith(name + field + ", ")
    [entry] = [m for m in real["mapping"] if rows[m["step"]]["pc"] == 4]
    assert entry["role"] == "resource"
    assert real["formal"]["text"][entry["start"]:entry["end"]] == "memory(3, 64, 32, 0)"
    # transfer and transferFrom reach the same physical allowance
    # checks. Only the first knows that the sender equals CALLER.
    for selector, direct in [("0xa9059cbb", True), ("0x23b872dd", False)]:
        branch = next(x["branch"] for x in real["layouts"] if x["selector"] == selector)
        body = real["formal"]["reading"][branch["readingStart"]:branch["readingEnd"]]
        assert ("slot.mapping(4," in body) != direct
        assert body.count("evm.sstore(") == (2 if direct else 3)
        assert body.count("evm.caller()") == 1
        sites = [m for m in real["mapping"]
                 if branch["start"] <= m["start"] and m["end"] <= branch["end"]]
        assert any(rows[m["step"]]["pc"] == 2253 for m in sites) != direct
        [caller] = [m for m in sites if rows[m["step"]]["pc"] == 1757]
        assert caller["role"] == ("resource" if direct else "value")
        assert real["formal"]["text"][caller["start"]:caller["end"]] == ("2" if direct else "evm.caller()")
        # The original debit and the successful guard use the same
        # mapping address. The fee, both SLOADs and the actual SSTORE
        # remain in order. No assumption about the storage value is used.
        slot = "x8" if direct else "x9"
        ops = {pc: [m for m in sites if rows[m["step"]]["pc"] == pc]
               for pc in (1742, 1743, 2180, 2183, 2241, 2319, 2324, 2331)}
        def snippet(link):
            return real["formal"]["text"][link["start"]:link["end"]]
        [original] = ops[1742]
        assert snippet(original) == f"slot.mapping(3, {'x7' if direct else 'x5'})"
        assert {m["role"]: snippet(m) for m in ops[2319]} == {
            "resource": "memory(30, 0, 64, 6)", "value": slot}
        for pc in (1743, 2324):
            [load] = ops[pc]
            assert snippet(load) == f"evm.sload({slot})"
        [store] = ops[2331]
        assert snippet(store).startswith(f"evm.sstore({slot}, ")
        if not direct:
            # The second nested mapping reuses the entire address. Its
            # old inner hash and caller sample have only a payment left.
            assert {m["role"]: snippet(m) for m in ops[2241]} == {
                "resource": "memory(30, 0, 64, 6)", "value": "x15"}
            for pc, cost in [(2180, "memory(30, 0, 64, 6)"), (2183, "2")]:
                [fee] = ops[pc]
                assert fee["role"] == "resource" and snippet(fee) == cost
            for pc in (1910, 2044):
                uses = {m["role"]: m for m in sites if rows[m["step"]]["pc"] == pc}
                assert set(uses) == {"resource", "value"}
                for role, token in (("resource", "2"), ("value", "x11")):
                    link = uses[role]
                    assert real["formal"]["text"][link["start"]:link["end"]] == token
        for pc in (1810, 1977):
            [jump] = [m for m in sites if rows[m["step"]]["pc"] == pc]
            assert jump["role"] == ("resource" if direct else "statement")
            if direct:
                assert real["formal"]["text"][jump["start"]:jump["end"]] == "10"
    assert {m["step"] for m in real["mapping"]} == set(range(len(rows)))
    assert real["formal"]["text"] == cli("--formal", weth).decode()
    verify_text(path.with_suffix(".evm"), weth, real["formal"]["text"])
    for src, short, long in [(prefix + "f15b00", 13, 12), (prefix + "005bf1", 13, 12),
                             (changed_weth, 175, 13)]:
        partial = artifact(src)
        diag = partial["formal"]
        assert diag["status"] == "hir-only" and isinstance(diag["pc"], int), diag
        guard = diag["guard"].copy()
        selectors = guard.pop("selectors")
        assert guard == {"limit": 4, "free": "0x60", "short": short, "long": long}
        if src == changed_weth:
            assert len(selectors) == 11
            assert selectors[0] == {"pc": 54, "selector": "0x06fdde03", "target": 185}
            assert selectors[-1] == {"pc": 164, "selector": "0xdd62ed3e", "target": 980}
            changed = copy.deepcopy(partial)
            changed["formal"]["guard"]["selectors"][0]["target"] = selectors[-1]["target"]
            assert verify(path, changed, 1, src)["behavior"] == "rejected"
        else:
            assert selectors is None
        if src == changed_weth:
            assert diag["pc"] == 1089 and "underflow" in diag["reason"], diag
        else:
            assert diag["pc"] == (12 if src == prefix + "f15b00" else 14) and "underflow" in diag["reason"], diag
        assert {"reading", "text", "certificate"}.isdisjoint(diag) and not partial["mapping"]
        assert cli(src, code=1) == cli("--formal", src, code=1) == b""
        assert verify(path, partial, source=src)["behavior"] == "hir-only"


def structured_contracts(temp):
    # Exercise native serialization and independent replay of the publicly
    # returned tree. The compositional Lean proofs quantify over all worlds.
    path = temp / "structured.json"
    trailing = artifact("005b")
    assert trailing["formal"]["reading"] == "stop"
    assert [r["pc"] for r in trailing["formal"]["certificate"]["rows"]] == [0]
    assert [r["pc"] for r in trailing["disassembly"]] == [0, 1]
    assert verify(path, trailing, source="005b")["ok"]

    # Replay the previous canonical spelling with the exact same
    # checkpoints. Also reject a renamed guard with the old polarity.
    guard = "346007575f5ffd5b00"
    tail = ' @gas(3, 10) 0) { @gas(2, 2) revert hex"" };\n@gas(1) stop'
    for profile in ("evm64", "unrestricted"):
        prefix = f'evm-lang osaka message {profile}\n@code(hex"{guard}")\n'
        current = prefix + "if (evm.callvalue() ==" + tail
        assert cli("--formal", "--reading-context", profile, guard).decode() == current
        verify_text(path.with_suffix(".evm"), guard, current)
        for stale in ("unless (evm.callvalue() !=", "if (evm.callvalue() !="):
            verify_text(path.with_suffix(".evm"), guard, prefix + stale + tail, 1)

    proxy = "363d3d373d3d3d363d73" + "11"*20 + "5af43d82803e903d91602b57fd5bf3"
    for source, uses in [
        (guard, ["if (evm.callvalue() == 0)", 'revert hex""', "stop"]),
        ("34600557005b5f5ffd", ["if (evm.callvalue() != 0)", 'revert hex""', "stop"]),
        ("61ab", ["stop"]),
        ("5f", ["stop"]),
        ("5000", ["evm.stack_underflow(2)"]),
        ("0c", ["invalid"]),
        ("5f56", ["evm.bad_jump()"]),
        ("60015f57", ["evm.bad_branch()"]),
        ("5f355f5700", ["if ", "evm.bad_branch()", "stop"]),
        ("5f5f5ff000", ["evm.create_from(0, buffer.view(0, 0))", "stop"]),
        ("5f5f5f5ff500", ["evm.create2_from(0, buffer.view(0, 0), 0)", "stop"]),
        ("5fff", ["evm.selfdestruct(0)"]),
        # One recursive negation, with a separate signed-minimum revert.
        ("60075f356019565b5f5260205ff35b80600160ff1b146034575b5f5f821215603057"
         "602a825f03600e565b91505090565b5090565b60ab5f5360015ffd",
         ["evm.slt", "0x8" + "0" * 63, "revert ", "return "]),
        # Two 16-bit code-table entries point to distinct STOP blocks.
        ("5f3560e01c60026002820660011b61001c01601e395f51565b005b000018001a",
         ["% 2", "evm.code()", "evm.bad_jump()", "stop"]),
        ("5f356302751cec14600c57005b00", ["if (0x2751cec == evm.calldataload(0))"]),
        ("5f356302751cec1415600d57005b00", ["if (0x2751cec != evm.calldataload(0))"]),
        ("5f356302751cec145b600d57005b00", ["if (0x2751cec == evm.calldataload(0))"]),
        ("5f351580600857005b00", ["if (evm.calldataload(0) == 0)"]),
        ("5f356003105f5260205ff3", ["bool.word((3 < evm.calldataload(0)))"]),
        ("60043573" + "ff"*20 + "165f5260205ff3", ["cast<address>(abi.head(0))"]),
        ("6005355f5260205ff3", ["evm.calldataload(5)"]),
        ("34602001355f5260205ff3", ["abi.field(evm.callvalue(), 1)"]),
        ("60043460200201355f5260205ff3", ["abi.element(4, evm.callvalue())"]),
        ("60043460100201355f5260205ff3", ["evm.calldataload("]),
        ("5b5f56", ["loop", "continue"]),
        ("5f355b8015600f57600190036002565b5f5260205ff3", ["mut ", "loop", "continue", "return pack_bytes<uint256>"]),
        ("5f3580156014575b8015601457600190036007565b5f5260205ff3", ["break x", "loop -> uint256", "continue"]),
        ("5f34f3", ['return hex""']),
        ("5f34fd", ['revert hex""']),
        ("5f5400", ["evm.sload(0)", "stop"]),
        ("345f555f545f5260205ff3", ["evm.callvalue()", "evm.sstore(", "evm.sload(", "return pack_bytes<uint256>"]),
        ("5f355f3560020a5f5260205ff3", ["evm.calldataload(", "evm.exp(", "return pack_bytes<uint256>"]),
        ("345f5260205ff3", ["evm.callvalue()", "return pack_bytes<uint256>"]),
        ("3460805260206080fd", ["evm.callvalue()", "revert pack_bytes<uint256>"]),
        ("345f52601f5ff3", ["return slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 0, 31)"]),
        ("346040526002605efd", ["revert slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 30, 2)"]),
        ("345f5360015ff3", ["pack_bytes<uint8>", "return slice_zero_padded(buffer, 0, 1)"]),
        ("345f5260206001f3", ["return slice_zero_padded(overlay(buffer, 0, pack_bytes<uint256>(evm.callvalue())), 1, 32)"]),
        ("345f52601f5f60015e60205ff3", ["overlay(buffer, 1, slice_zero_padded(buffer, 0, 31))"]),
        ("345f525f515f5260205ff3", ["return pack_bytes<uint256>(evm.callvalue())"]),
        ("345f5260205f205f5260205ff3", ["return pack_bytes<uint256>(unpack_bytes<uint256>(evm.keccak256(pack_bytes<uint256>(evm.callvalue()))))"]),
        # Out-of-order stores, then overlap with only a four-byte prefix left.
        ("333460205260005260406000f3", ["return (pack_bytes<uint256>(x0) ++ pack_bytes<uint256>(evm.callvalue()))"]),
        ("333460005260045260246000fd", [
            "revert (slice_zero_padded(pack_bytes<uint256>(evm.callvalue()), 0, 4) ++ pack_bytes<uint256>(x0))"]),
        # The second MLOAD reuses the first word, including its lexical name.
        ("336000526040516040510160205260406000f3", ["slice_zero_padded(x1, 64, 32)", "(x2 + x2)"]),
        ("345f52595f5260205ff3", ["32 * resource.paid_words()"]),
        ("60205f5f333c60205ff3", ["evm.accountCode("]),
        ("60205f5f3960205ff3", ["evm.code()"]),
        (proxy, ["evm.calldata()", "evm.gas()", "evm.delegatecall_into(", "buffer.view(",
                 "slice(evm.returndata(),", "if !(x9)", "revert slice_zero_padded", "return slice_zero_padded"]),
    ]:
        data = artifact(source)
        formal = data["formal"]
        assert formal["status"] == "certified" and formal["certificate"]["kind"] == "structured", formal
        assert all(use in formal["reading"] for use in uses), formal["reading"]
        assert cli(source).decode().rstrip("\n") == formal["reading"]
        assert formal["text"] == cli("--formal", source).decode()
        assert formal["text"].startswith(HEADER + '@code(hex"' + source + '")\n')
        assert verify(path, data, source=source)["ok"]
        prices = payment_spans(formal["text"])
        previous = 0
        for loc in (entry for entry in data["mapping"] if entry["role"] == "resource"):
            assert loc["start"] >= previous
            previous = loc["end"]
            charge = fixture_price(source, formal["certificate"]["rows"], loc["step"])
            assert prices.get((loc["start"], loc["end"])) == charge, (loc, source)
        for loc in data["mapping"]:
            assert 0 <= loc["readingStart"] <= loc["readingEnd"] <= len(formal["reading"].encode())
            assert loc["origins"][0]["pc"] == formal["certificate"]["rows"][loc["step"]]["pc"]
        if "evm.slt" in uses:
            # Only the initial sign test should survive. The boundary value
            # still has its own arm when subtraction wraps.
            assert formal["reading"].count("evm.slt(") == 1
        if source in ("61ab", "5f"):
            # The implicit stop occupies no physical byte. The last source
            # instruction pays its real gas, even with a padded immediate.
            rows = formal["certificate"]["rows"]
            assert len(rows) == 1 and rows[0]["width"] == len(source) // 2
            assert formal["text"].endswith("@gas(" + str(rows[0]["gas"]) + ") stop")
        if source in ("345f5260205ff3", "3460805260206080fd"):
            assert "evm.mstore" not in formal["reading"] and ".memory(" not in formal["reading"]
            assert "memory(3," in formal["text"]
            writer = next(loc for loc in data["mapping"] if loc["origins"][0]["kind"] == "word-writer")
            assert data["source"][2 + 2*writer["origins"][0]["pc"]:][:2] == "52"
            assert "pack_bytes" in formal["reading"][writer["readingStart"]:writer["readingEnd"]]
            edited = formal["text"].replace("memory(3,", "memory(0,")
            verify_text(path.with_suffix(".evm"), source, edited, code=1)
        if source in ("345f525f515f5260205ff3", "345f5260205f205f5260205ff3",
                      "333460205260005260406000f3", "333460005260045260246000fd"):
            assert "buffer" not in formal["reading"]
            assert "overlay(" not in formal["reading"]
        if source == "345f525f515f5260205ff3":
            assert "unpack_bytes" not in formal["reading"]
            assert list(prices.values()).count("memory(3, 0, 32, 0)") == 3
        if source == "336000526040516040510160205260406000f3":
            assert formal["reading"].count("slice_zero_padded(x1, 64, 32)") == 1
            assert list(prices.values()).count("memory(3, 64, 32, 0)") == 2
            writer = next(loc for loc in data["mapping"] if loc["origins"][0]["kind"] == "byte-writer")
            span = formal["reading"][writer["readingStart"]:writer["readingEnd"]]
            assert span == "pack_bytes<uint256>(evm.caller())"
            assert formal["text"][writer["start"]:writer["end"]] == "pack_bytes<uint256>(@use(x0))"
            verify_text(path.with_suffix(".evm"), source, formal["text"].replace("@use(x0)", "x0"), 1)
            verify_text(path.with_suffix(".evm"), source, formal["text"].replace("@inline x0", "let x0"), 1)
            edited = formal["text"].replace("memory(3, 64, 32, 0)", "memory(2, 64, 32, 0)", 1)
            verify_text(path.with_suffix(".evm"), source, edited, code=1)
        if "buffer = overlay(" in formal["reading"]:
            assert formal["reading"].startswith('mut buffer = hex"";\n')
        if source == proxy:
            padded = formal["text"].replace("slice(evm.returndata()", "slice_zero_padded(evm.returndata()")
            verify_text(path.with_suffix(".evm"), source, padded, code=1)
            bad = copy.deepcopy(data)
            bad["formal"]["text"] = bad["formal"]["text"].replace("evm.delegatecall_into", "evm.staticcall_into")
            assert verify(path, bad, 1, source)["behavior"] == "rejected"
            modified = copy.deepcopy(data)
            modified["mapping"][-1]["origins"][0]["pc"] += 1
            replay = verify(path, modified, 1, source)
            assert replay["behavior"] == "certified" and replay["mapping"] == "rejected"


def check_shared_transfers(temp):
    # This small layered graph has two possible successors at every level.
    # Vary the active prefix between one and three words. The public
    # reader must locate each handoff, including label zero.
    code = bytearray.fromhex("5f3560e01c631122334414610012575f5ffd")
    labels = {}
    jumps = []
    height = 0
    for i in range(12):
        width = [1, 2, 3, 2, 1][i % 5]
        for side in range(2 if i else 1):
            labels[i, side] = len(code)
            code.append(0x5B)
            code.extend([0x34 if side else 0x33] * max(0, width - height))
            code.extend([0x50] * max(0, height - width))
            if i < 11:
                code.extend([0x60, i + 4, 0x35])
                for branch, op in [(1, 0x57), (0, 0x56)]:
                    jumps.append((len(code) + 1, (i + 1, branch)))
                    code.extend([0x61, 0, 0, op])
            else:
                code.extend([0x5F, 0x52, 0x60, 0x20, 0x5F, 0xF3 if side else 0xFD])
        height = width
    for pos, key in jumps:
        code[pos:pos + 2] = labels[key].to_bytes(2, "big")
    source = code.hex()
    assert source == (Path(__file__).parent / "Fixtures/shared-transfers.hex").read_text().strip()
    data = artifact(source)
    formal = data["formal"]
    cert = formal["certificate"]
    regions = cert["regions"]
    assert regions and {r["tag"] for r in regions} == set(range(len(regions)))
    assert {m["step"] for m in data["mapping"]} == set(range(len(cert["rows"])))
    assert formal["reading"].count("continue") == 1
    assert {r.get("preserved", 0) for r in regions} == {0, 1, 2}
    widths = set()
    for r in regions:
        row = cert["rows"][r["step"]]
        assert r["pc"] == row["pc"] and row["opcode"] == 0x5B and row["gas"] == 1
        assert r["jumps"]
        for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            body = r["body"]
            assert body[lo] < body[hi] <= len(formal[view].encode())
            for jump in r["jumps"]:
                part = formal[view].encode()[jump[lo]:jump[hi]].decode()
                assert (part == str(r["tag"]) or
                        (part.startswith(f"({r['tag']}, ") and part.endswith(")")))
                widths.add(part.count(", "))
    assert widths == {0, 1, 3}
    # The first two incoming values are still live at this callee.
    # The local transfer updates x3 and the tag, in that order.
    [local] = [r for r in regions if r["tag"] == 0]
    block = local["body"]
    body = formal["reading"][block["readingStart"]:block["readingEnd"]]
    assert local["preserved"] == 2 and re.search(r"x3 = x5;\s+x0 = x4$", body)
    assert not re.search(r"\bx[12] = ", body)
    path = temp / "transfers.json"
    assert verify(path, data, source=source)["ok"]
    local["preserved"] -= 1
    assert verify(path, data, 1, source)["mismatches"] == ["formal"]
    local["preserved"] += 1
    regions[0]["jumps"][0]["end"] += 1
    assert verify(path, data, 1, source)["mismatches"] == ["formal"]


def check_adjacent_gas(temp):
    # The GAS sample and the enclosing interaction have distinct bytecode
    # locations, including when the language discards the call result.
    for opcode, inputs, name in [(0xF1, 6, "call"), (0xF2, 6, "callcode"),
                                 (0xF4, 5, "delegatecall"), (0xFA, 5, "staticcall")]:
        begin = "5f" * inputs + "5a"
        finish = f"{opcode:02x}5000"
        source = begin + finish
        data = artifact(source)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        assert len(rows) == inputs + 4
        assert {x["step"] for x in data["mapping"]} == set(range(len(rows)))
        for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            text = doc[view]
            assert text.count("evm.gas()") == 1
            spans = {rows[x["step"]]["opcode"]: (x[lo], x[hi])
                     for x in data["mapping"] if x["role"] in ("value", "statement")}
            gas, call = spans[0x5A], spans[opcode]
            assert text[slice(*gas)] == "evm.gas()"
            assert text[slice(*call)].startswith(f"evm.{name}_into(evm.gas(), ")
            assert call[0] < gas[0] < gas[1] < call[1]
        path = temp / "gas-arg.evm"
        verify_text(path, source, doc["text"])
        verify_text(path, source, doc["text"].replace("evm.gas()", "evm.number()"), code=1)
        # The sample precedes two additional paid instructions. Its value
        # cannot be obtained by reading the gas balance at the later call.
        apart = artifact(begin + "5f50" + finish)["formal"]
        assert apart["status"] == "certified" and " = evm.gas();" in apart["reading"]
        assert f"evm.{name}_into(evm.gas()" not in apart["reading"]


def check_prefixed_words(temp):
    # Two different selectors, a mix of exits and both numeric spellings.
    # Check serialized links and mutation rejection, not the algebra of packing.
    code = bytearray()
    expected = {}
    for i in range(14):
        if i < 13:
            code.extend([0x60, i, 0x35, 0x61, 0, 0, 0x57])
            fix = len(code) - 3
        code.extend(bytes.fromhex("33600401604052" + "604051600401604052" * 11))
        prefix = ["4e487b71", "12345678"][i % 2]
        code.extend(bytes.fromhex("63" + prefix + "60e01b5f52"))
        word = "fd" * 32 if i == 1 else "010000" if i == 2 else f"{17+i:02x}"
        code.append(0x5F + len(word) // 2)
        code.extend(bytes.fromhex(word + "60045260245f"))
        expected[len(code)] = ("revert" if i % 3 else "return", prefix, int(word, 16))
        code.append(0xFD if i % 3 else 0xF3)
        if i < 13:
            code[fix:fix + 2] = len(code).to_bytes(2, "big")
            code.append(0x5B)
    source = code.hex()
    assert source == (Path(__file__).parent / "Fixtures/shared-words.hex").read_text().strip()
    data = artifact(source)
    doc = data["formal"]
    cert = doc["certificate"]
    assert {s["step"] for s in data["mapping"]} == set(range(len(cert["rows"])))
    for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
        text = doc[view]
        calls = {}
        for f in cert["functions"]:
            body = f["body"]
            m = re.fullmatch(r'\(hex"(\w{8})" \+\+ pack_bytes<uint256>\(x0\)\)', text[body[lo]:body[hi]])
            if not m:
                continue
            assert len(f["calls"]) == 7
            for use in f["calls"]:
                calls[use[lo]] = (m[1], text[use[lo]:use[hi]])
        found = {}
        for s in data["mapping"]:
            pc = cert["rows"][s["step"]]["pc"]
            if s["role"] != "statement" or pc not in expected:
                continue
            op, arg = text[s[lo]:s[hi]].split(" ", 1)
            prefix, call = calls[s[lo] + len(op) + 1]
            assert call == arg
            found[pc] = (op, prefix, int(arg.split("(")[1][:-1], 0))
        assert found == expected and len(calls) == len(found)
    assert verify(temp / "words.json", data, source=source)["ok"]
    for before, after in [('hex"12345678"', 'hex"12345679"'), ("(0x10000)", "(0x10001)")]:
        assert before in doc["text"]
        verify_text(temp / "words.evm", source, doc["text"].replace(before, after, 1), code=1)


def check_layout_evidence(temp):
    # A dispatcher can itself be the first statement of a shared tail.
    source = "5f3560e01c80631122334414601b576355667788146025575f5ffd5b50602a600155602b565b602b6002555b00"
    data = artifact(source)
    assert [e["selector"] for e in data["layouts"]] == ["0x11223344", "0x55667788"]
    for e in data["layouts"]:
        for view, start, end in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            assert e["selector"] in data["formal"][view][e[start]:e[end]]
    # A shared stop is outside both arms. The branch links must not
    # silently include the other selector or the common continuation.
    for e, op in zip(data["layouts"], ("evm.sstore(1, 42)", "evm.sstore(2, 43)"), strict=True):
        arm = e["branch"]
        for view, start, end in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            text = data["formal"][view].encode()[arm[start]:arm[end]].decode()
            assert text.count("evm.sstore") == 1 and op in text and "stop" not in text
    assert verify(temp / "joined.json", data, source=source)["layouts"] == "replayed"
    data["layouts"][0]["branch"]["end"] += 1
    assert verify(temp / "joined.json", data, 1, source)["mismatches"] == ["layouts"]

    # A conditional can guard the last selector even when its failure
    # path is another branch. Both alternatives must end the frame.
    head = "5f3560e01c631122334414601957"
    for reject in ("346015575f5ffd5b5f5ffd", "346007575f5ffd5b5f5ffd"):
        source = head + reject + "5b6004355f5260205ff3"
        data = artifact(source)
        [f] = data["layouts"]
        [arg] = f["params"]
        body = f["branch"]
        assert arg["word"] == 0 and not body.get("shared")
        assert data["formal"]["reading"][body["readingStart"]:body["readingEnd"]] == (
            "return pack_bytes<uint256>(abi.head(0))")
    # The terminating side can also have a selector. Its own word
    # must remain separate from the read after the last guard.
    source = "5f3560e01c80631122334414602557635566778814601b575f5ffd5b6024355f5260205ffd5b506004355f5260205ff3"
    data = artifact(source)
    outer, inner = data["layouts"]
    assert [outer["selector"], inner["selector"]] == ["0x11223344", "0x55667788"]
    assert [[p["word"] for p in q["params"]] for q in [outer, inner]] == [[0], [1]]
    assert inner["branch"]["end"] <= outer["branch"]["start"]

    # Distinct comparisons can select a common body. A second dispatch
    # after the join must prevent borrowing the next selector's reads.
    source = "5f3560e01c80631122334414601b57635566778814601d575f5ffd5b505b6004355f5260205ff3"
    data = artifact(source)
    a, b = data["layouts"]
    assert a["branch"] == b["branch"] and a["branch"]["shared"]
    assert a["params"] == b["params"] and a["params"][0]["word"] == 0
    assert a["end"] < b["start"] < b["branch"]["start"]
    assert verify(temp / "shared.json", data, source=source)["ok"]
    a["branch"]["shared"] = False
    assert verify(temp / "shared.json", data, 1, source)["mismatches"] == ["layouts"]
    split = "5f3560e01c80631122334414601c5780635566778814601c575f5ffd5b6399aabbcc146029575f5ffd5b6004355f5260205ff3"
    a, b, c = artifact(split)["layouts"]
    assert not a["params"] and not b["params"] and c["params"][0]["word"] == 0

    prefix = "5f3560e01c6312345678146011575f80fd5b600435"
    out = "5f5260205ff3"

    def guarded(test, body=""):
        code = prefix + test
        return code + "60" + f"{len(code)//2 + 6:02x}" + "575f5ffd5b" + body + out

    def parameters(code):
        [entry] = artifact(code)["layouts"]
        assert entry["selector"] == "0x12345678"
        return entry["params"]

    # A relocated operand must link to the consuming expression in both
    # texts. Its arithmetic role does not imply a declared Solidity type.
    for body, role, op in [("600702", "arithmetic", "*"), ("600712", "signed", "evm.slt"),
                           ("600711", "unsigned", ">")]:
        source = prefix + body + out
        data = artifact(source)
        [arg] = data["layouts"][0]["params"]
        assert arg["candidate"] == "unknown"
        [use] = arg["uses"]
        assert (use["role"], use["operation"]) == (role, op)
        for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            assert op in data["formal"][view].encode()[use[lo]:use[hi]].decode()
        assert verify(temp / "operand.json", data, source=source)["ok"]
        use["operation"] = "invented"
        assert verify(temp / "operand.json", data, 1, source)["mismatches"] == ["layouts"]

    # Only uses of the same untruncated head can support the estimate.
    # Changing the compared constant or the operand invalidates it.
    [signed] = parameters(guarded("80", "5f13"))
    assert signed["candidate"] == "int256" and signed["evidence"] == ["head", "byUse"]
    assert {(u["role"], u["operation"]) for u in signed["uses"]} == {
        ("signed", "evm.sgt"), ("zero", "==")}
    assert parameters(guarded("80", "600713"))[0]["candidate"] == "unknown"
    assert all(p["candidate"] == "unknown" for p in parameters(guarded("80", "6024355f13")))
    for write in ("55", "5d"):
        test = prefix + "80602435106020575f5ffd5b5f"
        [value, check] = parameters(test + write + "00")
        assert value["candidate"] == "uint256" and check["candidate"] == "unknown"
        assert {u["role"] for u in value["uses"]} == {"stored", "unsigned"}
        assert parameters(test + "90" + write + "00")[0]["candidate"] == "unknown"
    for op in ("08", "09"):
        value = parameters(prefix + "806007026008600983" + op + "01" + out)[0]
        assert value["candidate"] == "uint256" and value["bits"] is None
        assert {u["role"] for u in value["uses"]} == {"modular", "arithmetic"}
        other = parameters(prefix + "60070260086009602435" + op + "01" + out)
        assert all(p["candidate"] == "unknown" for p in other)

    # Guard orientation and the exact spans survive rendering and replay.
    # A small checked domain is compatible with several ABI declarations.
    for test, op, left, limit in [("60058110", ">=", True, "5"), ("80600511", "<=", False, "5"),
                                  ("6005811115", ">", True, "6"), ("8060051015", "<", False, "6")]:
        source = guarded(test, "602002")
        data = artifact(source)
        [arg] = data["layouts"][0]["params"]
        bound = arg["upperBound"]
        assert arg["candidate"] == "unknown" and "validated" not in arg["evidence"]
        assert bound["operation"] == op and bound["wordFirst"] is left and bound["exclusive"] == limit
        assert bound["below"] is False  # The visible condition now selects the failing arm.
        for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            formula = data["formal"][view][bound[lo]:bound[hi]]
            assert re.fullmatch(r"\(" + (r"x\d+ " + op + " 5" if left else "5 " + op + r" x\d+") + r"\)", formula)
        assert verify(temp / "limit.json", data, source=source)["ok"]
        bound["below"] = True
        assert verify(temp / "limit.json", data, 1, source)["mismatches"] == ["layouts"]
        bound["below"] = False
        bound["exclusive"] = "256"
        assert verify(temp / "limit.json", data, 1, source)["mismatches"] == ["layouts"]
    assert "upperBound" not in parameters(guarded("60058111", "602002"))[0]

    # The word used as a mapping key also participates in unsigned
    # division. An ordering check on the key alone has weaker evidence.
    key = prefix + "805f52600360205260405f205490"
    [index] = parameters(key + "04" + out)
    assert index["candidate"] == "uint256" and index["evidence"] == ["head", "byUse"]
    assert {(u["role"], u["operation"]) for u in index["uses"]} == {
        ("mappingKey", "slot.mapping"), ("unsigned", "/")}
    assert parameters(key + "10" + out)[0]["candidate"] == "unknown"
    # Change just the source of a call value. The unsigned comparison
    # by itself cannot support the same candidate.
    send = prefix + "803411601e575f5ffd5b5f5f5f5f"
    [amount] = parameters(send + "84602a5af15000")
    assert amount["candidate"] == "uint256" and amount["bits"] is None
    assert {(u["role"], u["operation"]) for u in amount["uses"]} == {
        ("unsigned", "<="), ("value", "evm.call_into")}
    assert parameters(send + "5f602a5af15000")[0]["candidate"] == "unknown"

    # An unused scalar may disappear, while the actual input narrowing
    # remains observable to the layout walk on the original expression.
    dead_cast = prefix + "8073" + "ff" * 20 + "165000"
    dead = artifact(dead_cast)
    [arg] = dead["layouts"][0]["params"]
    assert arg["candidate"] == "address" and "mask" in arg["evidence"]
    assert "cast<address>" not in dead["formal"]["reading"]

    # An actual redundant AND is different evidence from an inequality
    # alone, even when both render the very same reading.
    bound = "6101008110"
    bare = guarded(bound)
    assert parameters(bare)[0]["candidate"] == "unknown"
    for masks in ("60ff16", "60ff1660ff16"):
        source = guarded(bound, masks)
        assert cli(source) == cli(bare)
        data = artifact(source)
        [arg] = data["layouts"][0]["params"]
        assert arg["candidate"] == "uint8" and arg["bits"] == 8 and "mask" in arg["evidence"]
        assert verify(temp / "masked.json", data, source=source)["ok"]
        arg["bits"] = 16
        bad = verify(temp / "masked.json", data, 1, source)
        assert bad["mismatches"] == ["layouts"] and bad["behavior"] == "certified"
    other = parameters(guarded(bound, "5060243560ff16"))
    assert [p["candidate"] for p in other] == ["unknown", "uint8"]

    # An ABI width check dominates later weaker uses. An equality
    # against a different argument cannot provide this justification.
    address = "8073" + "ff" * 20 + "16"
    assert parameters(guarded(address + "8114", "1515"))[0]["candidate"] == "address"
    assert parameters(guarded("8060ff168114", "61ffff16"))[0]["candidate"] == "uint8"
    wrong = parameters(guarded(address + "60243514", "1515"))
    assert wrong[0]["candidate"] == "unknown" and "conflict" in wrong[0]["evidence"]
    for body in ("1515", "5f1415"):
        p = parameters(prefix + body + out)[0]
        assert p["candidate"] == "bool" and "boolean" in p["evidence"]
    for tail in ("15" + out, "601b575f5ffd5b00"):
        assert parameters(prefix + tail)[0]["candidate"] == "unknown"

    # A checked multiply may use a normalized nonzero flag while still
    # multiplying or dividing by the original word. A use of the flag
    # itself as an integer does not establish that the raw input is one.
    for body in ("80151502", "8060070290151501", "8015159004", "80151503600702"):
        [arg] = parameters(prefix + body + out)
        assert arg["candidate"] == "unknown" and "boolean" not in arg["evidence"]
        assert {"arithmetic", "nonzero"} <= set(arg["evidence"])
    [normalized] = parameters(prefix + "801515600702" + out)
    assert normalized["candidate"] == "bool" and "arithmetic" not in normalized["evidence"]
    source = guarded("8015158114", "600702")
    data = artifact(source)
    [arg] = data["layouts"][0]["params"]
    assert arg["candidate"] == "bool" and {"validated", "arithmetic"} <= set(arg["evidence"])
    assert verify(temp / "boolean.json", data, source=source)["ok"]
    arg["evidence"].remove("validated")
    assert verify(temp / "boolean.json", data, 1, source)["mismatches"] == ["layouts"]

    # An earlier allocation can move the effective array start. The
    # pointer, byte displacement and stride must all agree. A write at
    # the exact length-scaled end can leave the candidate intact.
    def copied(offset, read, index="", middle="", reload=False, sentinel=False):
        cursor = "604051602001604052604051" if reload else "604051"
        before = prefix[:-6] + cursor + "6004356004018035602002"
        moves = "809160200183" if sentinel else "9060200182"
        code = before + moves + f"60{offset:02x}0137" + middle + f"60{read:02x}01" + index
        return parameters(code + "5173" + "ff"*20 + "16" + out)[0]

    # Specializing a known pointer to 160 should preserve the original
    # copy identity. Check evidence against the actual emitted spans on
    # both sides of the one-byte displacement boundary.
    for offset, expected in [(32, "address[]"), (33, "unknown[]")]:
        code = ("60806040525f3560e01c6312345678146016575f80fd5b" +
                "6040516004356004018035602002906020018260200137" +
                f"60{offset:02x}015173" + "ff"*20 + "16" + out)
        data = artifact(code)
        doc = data["formal"]
        assert "overlay(buffer, 160," in doc["reading"]
        [param] = data["layouts"][0]["params"]
        assert param["candidate"] == expected and param["stride"] == 32
        assert ("index" in param["evidence"]) == (offset == 32)
        for view, first, last in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            assert doc[view][param[first]:param[last]] == "abi.head(0)"
        assert verify(temp / "cursor-array.json", data, source=code)["ok"]

    assert copied(32, 32, reload=True)["candidate"] == "address[]"
    assert copied(64, 64, "3460200201")["candidate"] == "address[]"
    for delta in (0, 32, 64, 65):
        value = copied(delta, delta)
        assert value["candidate"] == "address[]" and value["stride"] == 32
        assert {"copy", "length", "index", "mask"} <= set(value["evidence"])
        assert copied(delta, delta + 1)["candidate"] == "unknown[]"
    assert copied(64, 64, "3460400201")["candidate"] == "unknown[]"
    assert copied(64, 64, middle="5f8160400152")["candidate"] == "unknown[]"
    for delta, expected in [(64, "address[]"), (65, "unknown[]")]:
        mark = f"8160{delta:02x}01015f90525f5450"
        assert copied(64, 64, middle=mark, sentinel=True)["candidate"] == expected

    # Preserve the length's source while reassociating selector-relative
    # offsets. Neither another head nor an off-by-one check is sufficient.
    def array(word="80", stride="a0", delta="602401"):
        code = prefix + word + "6004013560" + stride + "0201" + delta + "369011"
        return parameters(code + "60" + f"{len(code)//2+4:02x}" + "57005b5f5ffd")

    for suffix in ("602401", "600401602001", "602001600401"):
        [p] = array(delta=suffix)
        assert (p["kind"], p["stride"]) == ("array", 160) and "bounds" in p["evidence"]
    for ps in (array(word="602435"), array(stride="21"), array(delta="602301")):
        assert not any(p["kind"] == "array" for p in ps)

    # Offsets are from the dynamic base, including its 32-byte length.
    # The last load is in the second record. Never fabricate the
    # intervening members of the first record.
    words = ("806024013573" + "ff" * 20 + "165f52" +
             "806044013560ff166020528060c4013567" + "ff" * 8 + "16604052" + "60605ff3")
    source = prefix + "80806004013560a00201602401369011606657" + words + "5b5f5ffd"
    data = artifact(source)
    [arg] = data["layouts"][0]["params"]
    assert (arg["kind"], arg["stride"], arg["candidate"]) == ("array", 160, "unknown[]")
    assert [(f["offset"], f["candidate"]) for f in arg["fields"]] == [
        (32, "address"), (64, "uint8"), (192, "uint64")]
    assert "fields" in arg["evidence"] and "length" in arg["evidence"]
    assert verify(temp / "array-field.json", data, source=source)["ok"]
    arg["fields"][2]["offset"] = 32
    assert verify(temp / "array-field.json", data, 1, source)["mismatches"] == ["layouts"]

    # A head may be read in only one arm of a join. Keep its own
    # occurrence in both projections, without exporting its local mask.
    for branch in ("601e576024356020565b5f5b", "60215760243560ff166023565b5f5b"):
        source = prefix + branch + out
        data = artifact(source)
        first, second = data["layouts"][0]["params"]
        assert [first["word"], second["word"]] == [0, 1]
        assert second["candidate"] == "unknown" and second["evidence"] == ["head", "conditional"]
        for view, start, end in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            assert data["formal"][view].encode()[second[start]:second[end]] == b"abi.head(1)"
        assert verify(temp / "lazy.json", data, source=source)["ok"]

    # In rows[i] the two reads have element-relative offsets. Never
    # report them as fixed reads of rows[0], or cross a stride boundary.
    def indexed(stride="a0", offset="40"):
        check = prefix + "80806004013560a00201602401369011"
        words = ("60240160243560" + stride + "0201803573" + "ff" * 20 + "165f52" +
                 "60" + offset + "01356f" + "ff" * 16 + "1660205260405ff3")
        return check + "60" + f"{(len(check)+len(words))//2+3:02x}" + "57" + words + "5b5f5ffd"

    source = indexed()
    data = artifact(source)
    rows, index = data["layouts"][0]["params"]
    assert (rows["candidate"], rows["stride"], rows["fields"]) == ("unknown[]", 160, [])
    assert index["kind"] == "word" and "elementFields" not in index
    assert [(f["offset"], f["candidate"]) for f in rows["elementFields"]] == [
        (0, "address"), (64, "uint128")]
    # The first field and the length are both loads. Require the
    # distinct spans of the actual occurrences, including inlining.
    for view, start, end in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
        def excerpt(site):
            return data["formal"][view].encode()[site[start]:site[end]]
        assert excerpt(rows["lengthRead"]).startswith(b"evm.calldataload(")
        assert excerpt(rows["lengthRead"]) != excerpt(rows["elementFields"][0])
        assert excerpt(rows["elementFields"][0]) == b"evm.calldataload(x12)"
        assert excerpt(rows["elementFields"][1]) == b"abi.field(x12, 2)"
    assert verify(temp / "indexed.json", data, source=source)["ok"]
    rows["lengthRead"]["readingStart"] += 1
    assert verify(temp / "indexed.json", data, 1, source)["mismatches"] == ["layouts"]
    rows["lengthRead"]["readingStart"] -= 1
    rows["elementFields"][1]["offset"] = 32
    bad = verify(temp / "indexed.json", data, 1, source)
    assert bad["behavior"] == "certified" and bad["mismatches"] == ["layouts"]
    for off in ("41", "a0"):
        assert [f["offset"] for f in parameters(indexed(offset=off))[0]["elementFields"]] == [0]
    rows = parameters(indexed(stride="80"))[0]
    assert "conflict" in rows["evidence"] and "elementFields" not in rows


def check_abi_types(temp):
    # Compare both compiler pipelines with the declarations in the
    # named Solidity fixtures. Keep casts in the executable program
    # separate from inferred declarations and their supporting evidence.
    fixtures = Path(__file__).parent / "Fixtures/Layouts"

    def load(stem):
        source = (fixtures / (stem + ".hex")).read_text().strip()
        packet = artifact(source)
        assert packet["formal"]["status"] == "certified"
        assert verify(temp / "types.json", packet, source=source)["layouts"] == "replayed"
        for layout in packet["layouts"]:
            arm = layout["branch"]
            for p in layout["params"]:
                members = p["fields"] + p.get("elementFields", [])
                if p["kind"] in ("array", "bytes"):
                    members.append(p["lengthRead"])
                for observed in [p, *members]:
                    for lo, hi in [("start", "end"), ("readingStart", "readingEnd")]:
                        assert arm[lo] <= observed[lo] < observed[hi] <= arm[hi]
        return {item["selector"]: item["params"] for item in packet["layouts"]}

    def types(args):
        return [p["candidate"] for p in args]

    def fields(p, key="fields"):
        return [(f["offset"], f["candidate"]) for f in p[key]]

    for suffix in ("", "-viair"):
        amounts = load("amounts" + suffix)
        # Amounts.normalize(uint256) also returns a nonzero flag. Only
        # the via-IR decoder exposes both raw uses of the amount.
        [amount] = amounts["0x00dd6eef"]
        assert amount["candidate"] == ("uint256" if suffix else "unknown")
        assert set(amount["evidence"]) == {"head", "arithmetic", "nonzero"} | ({"byUse"} if suffix else set())
        assert {(u["role"], u["operation"]) for u in amount["uses"]} == (
            {("arithmetic", "+"), ("unsigned", ">")} if suffix else {("arithmetic", "+")})
        assert amount["bits"] is None
        assert types(amounts["0x31d6ef6d"]) == ["bool", "uint256" if suffix else "unknown"]
        if suffix:
            [flag, amount] = amounts["0x31d6ef6d"]
            assert "validated" in flag["evidence"] and "byUse" in amount["evidence"]
            assert {u["role"] for u in amount["uses"]} == {"arithmetic", "unsigned", "zero"}
        assert types(amounts["0xde2e0cf3"]) == ["bool"]
        # The checked product uses the first input in both MUL and DIV.
        # The other input has only a MUL witness.
        product = amounts["0xba88c3b7"]
        assert types(product) == ["uint256", "unknown"]
        assert product[0]["evidence"] == ["head", "byUse"] and product[0]["bits"] is None
        assert {(u["role"], u["operation"]) for u in product[0]["uses"]} == {
            ("arithmetic", "*"), ("unsigned", "/"), ("zero", "==")}
        assert types(amounts["0x2bec1547"]) == ["uint256" if suffix else "unknown"]

        typed = load("typed" + suffix)
        values = typed["0x8fe91bc2"]
        assert types(values) == ["int8", "int24", "int128", "int160", "bytes4", "bytes20"]
        assert all("validated" in p["evidence"] for p in values)
        assert all("signextend" in p["evidence"] for p in values[:4])
        assert all("leftAligned" in p["evidence"] for p in values[4:])
        assert types(typed["0x486a892d"]) == ["int24[]", "bytes4[]", "unknown" if suffix else "uint256"]
        assert types(typed["0x559d9c06"]) == ["unknown", "unknown"]
        # An output conversion alone does not check the raw input.
        assert types(typed["0x85b39782"]) == ["unknown"]
        assert "validated" not in typed["0xe83a9722"][0]["evidence"]

        windows = load("windows" + suffix)
        for key, offsets in (("0x01cd9057", [32, 64]), ("0x92e085ed", [64])):
            [arg] = windows[key]
            assert arg["kind"] == "bytes" and arg["stride"] == 1
            assert [f["offset"] for f in arg["fields"]] == offsets
        [envelope] = windows["0xbf03a530"]
        assert envelope["kind"] == "tuple" and fields(envelope) == [(0, "bytes"), (32, "address")]

        records = load("records" + suffix)
        assert types(records["0x1f731387"]) == ["unknown"]
        assert types(records["0x831e3a54"]) == ["address", "unknown", "bool"]
        assert ("conditional" in records["0x831e3a54"][1]["evidence"]) == bool(suffix)
        [first] = records["0x27ffbaa4"]
        row, index = records["0x96e6e0f3"]
        assert first["stride"] == row["stride"] == 160 and index["kind"] == "word"
        assert index["candidate"] == "uint256" and "byUse" in index["evidence"]
        assert fields(first) == [(32, "address"), (64, "uint8"), (96, "uint128"),
                                 (128, "unknown"), (160, "bool")]
        assert fields(row) == [] and fields(row, "elementFields") == [(0, "address"), (64, "uint128")]

    prefix = "5f3560e01c6312345678146011575f80fd5b600435"
    end = "5f5260205ff3"

    def head(suffix):
        return artifact(prefix + suffix)["layouts"][0]["params"][0]

    # A literal byte index of 31 or higher gives the identity. Operand
    # order matters. Never convert a nearly contiguous mask to bytes4.
    for op in ("601f0b", "60ff0b", "6002900b"):
        assert head(op + end)["candidate"] == "unknown"
    assert head("601e0b" + end)["candidate"] == "int248"
    high = "7fffffffff" + "00" * 28 + "16"
    check = "80" + high + "81146040575f5ffd5b" + end
    assert head(check)["candidate"] == "bytes4"
    assert head(check.replace("ffffffff", "fffeffff"))["candidate"] == "unknown"
    assert head(high + end)["candidate"] == "unknown"

    # Equal strides and field positions still allow different indices.
    intro = "80806004013560200201602401369011"
    first = "602401806024356020020135"
    same = intro + "606057" + first + "80" + high + "14605e575f5ffd5b005b5f5ffd"
    other = intro + "606857" + first + "906044356020020135" + high + "146066575f5ffd5b005b5f5ffd"
    assert head(same)["candidate"] == "bytes4[]"
    assert head(other)["candidate"] == "unknown[]"
    for delta in ("23", "25"):
        assert head("8080600401350160" + delta + "01369011602f5760240135" + end + "5b5f5ffd")["kind"] != "bytes"


def check_layouts(temp):
    # These fixtures were built from the neighbouring .sol files with
    # solc 0.8.33. Two independent scalar reads must not become a tuple.
    fixtures = Path(__file__).parent / "Fixtures/Layouts"
    for sample in ("standard", "viair", "array"):
        src = (fixtures / (sample + ".hex")).read_text().strip()
        data = artifact(src)
        layouts = {layout["selector"]: layout["params"] for layout in data["layouts"]}
        if sample == "array":
            assert layouts["0x1b27a36f"][0]["candidate"] == "bytes"
            assert [a["candidate"] for a in layouts["0x402cdfe7"]] == ["unknown", "unknown"]
            assert layouts["0xe310976e"][0]["candidate"] == "address[]"
        else:
            packet, = layouts["0x70cc73e8"]
            assert packet["kind"] == "tuple"
            assert [(e["offset"], e["candidate"]) for e in packet["fields"]] == [
                (0, "address"), (32, "uint8"), (64, "bytes")]
        for layout in data["layouts"]:
            for p in layout["params"]:
                loads = p["fields"] + ([p["lengthRead"]] if p["kind"] in ("bytes", "array") else [])
                for pos in loads:
                    for view, start, end in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
                        span = data["formal"][view].encode()[pos[start]:pos[end]]
                        assert span.startswith((b"evm.calldataload(", b"abi.field(")) and span.endswith(b")")
            for node in [layout, *layout["params"]]:
                visible = data["formal"]["reading"].encode()[node["readingStart"]:node["readingEnd"]]
                full = data["formal"]["text"].encode()[node["start"]:node["end"]]
                if b"@use(" in full:
                    # The shift is now an executable operand. The read
                    # retains its original local and sampling checkpoint.
                    assert re.fullmatch(rb"\(0x70cc73e8 != \(@use\(x[0-9]+\) >> 224\)\)", full)
                    assert visible == b"(0x70cc73e8 != (evm.calldataload(0) >> 224))"
                else:
                    assert visible == full and visible
        assert verify(temp / "layout.json", data, source=src)["layouts"] == "replayed"
        data["layouts"][0]["params"][0]["candidate"] = "invented"
        bad = verify(temp / "layout.json", data, 1, src)
        assert bad["layouts"] == "rejected" and bad["mismatches"] == ["layouts"]
        assert bad["behavior"] == "certified"


def check_budget_and_call_frames(path):
    # A bound on the *end* of a nonempty, affordable range. The zero
    # length case gives no bound on its start, even in the evm64 profile.
    for offset, excluded in [(2**42 - 33, False), (2**42 - 32, True), (2**42, True), (2**48 - 1, True)]:
        src = f"3465{offset:012x}5200"
        packet = artifact(src)
        formal = packet["formal"]
        issues = formal["certificate"]["excludedAccesses"]
        assert bool(issues) == excluded
        if excluded:
            site, = issues
            assert (site["offset"], site["size"]) == (str(offset), "32")
            prices = dict(groups(formal["text"]))[site["start"]]
            assert list(prices.values())[site["charge"]] == f"memory(3, {offset}, 32, 0)"
            verify(path, packet, source=src)
            site["offset"] = "0"
            verify(path, packet, 1, src)
        free = json.loads(cli("--artifact", "--reading-context", "unrestricted", src))
        assert free["formal"]["certificate"]["excludedAccesses"] == []
        assert free["formal"]["reading"] == formal["reading"]
    assert artifact("345f65040000000000f3")["formal"]["certificate"]["excludedAccesses"] == []

    # An external call using a possibly aliased cursor and a CALLER field.
    src = ("5f3560405260245f60405163aabbccdd60e01b8152338160040152"
           "602401604051809103906004611388fa5060245ff3")
    frame = artifact(src)
    view = frame["formal"]["reading"]
    assert "abi.packed_store<bytes4, uint256>" in view and "evm.caller()" in view
    assert "(0xaabbccdd << 224)" in view
    assert "evm.staticcall_into(" in view and "buffer.view(" in view
    assert verify(path, frame, source=src)["ok"]
    assert "abi.packed_store" not in artifact(src.replace("81600401", "81600501"))["formal"]["reading"]


def check_error_windows(temp, data):
    # The same source sites can occur in many inlined contexts. Check both
    # projections using the source PC instead of fixing lexical names.
    formal = data["formal"]
    rows = formal["certificate"]["rows"]
    for pc, mode, message in [(20006, "copy", "UniswapV2Library: IDENTICAL_ADDRESSES"),
                              (20202, "words", "UniswapV2Library: ZERO_ADDRESS"),
                              (3670, "words", "UniswapV2Router: EXPIRED")]:
        hits = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc and m["role"] == "statement"]
        assert hits
        names = set()
        for loc in hits:
            text = formal["text"][loc["start"]:loc["end"]]
            visible = formal["reading"][loc["readingStart"]:loc["readingEnd"]]
            match = re.fullmatch(r"revert f(\d+)\(buffer(?:, (\([^\n]+ != [^\n]+\)))?\)", visible)
            assert match
            paired = match[2] is not None
            if paired:
                assert pc in (20006, 20202) and text == visible
            else:
                assert text.startswith("revert f" + match[1] + "(@gas(") and text.endswith(" buffer)")
            helper = formal["certificate"]["functions"][int(match[1])]
            names.add(helper["id"])
            assert any(call["start"] == loc["start"] + 7 and call["end"] == loc["end"] and
                       call["readingStart"] == loc["readingStart"] + 7 and call["readingEnd"] == loc["readingEnd"]
                       for call in helper["calls"])
            block = helper["body"]
            for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
                body = formal[view][block[lo]:block[hi]]
                # Both the cursor reload and the final window need the exact message.
                assert "overlay(" not in body
                if paired:
                    assert body.startswith("if x1 {")
                    yes, no = body.split("} else {")
                    # The replayed first condition selects the second error on true.
                    arm = no if pc == 20006 else yes
                    charge = "3" if pc == 20006 else "3, 3"
                    if view == "text":
                        assert f"let x2 = @gas({charge}, memory(3, 64, 32, 0)) unpack_bytes" in arm
                    assert arm.count(f'abi.error_{mode}_window(x0, x2, ascii"{message}", ') == 2
                    assert body.count(f'ascii"{message}"') == 2
                else:
                    assert body.count(f'abi.error_{mode}_window(x0, x1, ascii"{message}", ') == 2
        assert len(names) == 1
        changed = formal["text"].replace('ascii"' + message + '"', 'ascii"wrong"', 1)
        verify_text(temp / f"shared-{mode}.evm", data["source"][2:], changed, code=1)

    # A nonzero byte after the declared string is part of the actual
    # word store. It must prevent lifting to a zero-padded word frame.
    raw = bytes.fromhex(data["source"][2:])
    prefix = bytes.fromhex("345060806040525b")
    packet = bytearray(raw[3569:3671])
    source = (prefix + packet).hex()
    doc = artifact(source)["formal"]
    assert 'ascii"UniswapV2Router: EXPIRED"' in doc["reading"]
    assert doc["text"].count("@frame(") == doc["reading"].count("abi.error_words(") == 1
    verify_text(temp / "wrong-role.evm", source, doc["text"].replace("@reload ", "@base ", 1), code=1)
    changed = doc["text"].replace("EXPIRED", "EXPIREx", 1)
    verify_text(temp / "error.evm", source, changed, code=1)
    message = b"UniswapV2Router: EXPIRED"
    packet[packet.index(message) + len(message)] = 1
    fallback = artifact((prefix + packet).hex())["formal"]
    assert fallback["status"] == "certified" and "abi.error_" not in fallback["reading"]


def check_shared_errors(temp):
    # Both arms build the selector with SHL, then jump to the same
    # physical cursor reload and revert.
    def packet(message, dest):
        return (bytes.fromhex("60405162461bcd60e51b81526020600482015260") + bytes([len(message)])
                + bytes.fromhex("60248201527f") + message.ljust(32, b"\0")
                + bytes.fromhex("604482015260640160") + bytes([dest, 0x56]))

    shared = bytes.fromhex("5b60405180910390fd")
    init = bytes.fromhex("60806040523460")
    second = len(init) + 2 + len(packet(b"fee", 0))
    dest = second + 1 + len(packet(b"amount", 0))
    source = (init + bytes([second, 0x57]) + packet(b"fee", dest)
              + b"\x5b" + packet(b"amount", dest) + shared).hex()
    data = artifact(source)
    doc = data["formal"]
    assert doc["status"] == "certified" and doc["text"].count("@frame(") == 2
    rows = doc["certificate"]["rows"]
    assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
    exits = [m for m in data["mapping"] if rows[m["step"]]["pc"] == dest + len(shared) - 1]
    assert [doc["reading"][m["readingStart"]:m["readingEnd"]] for m in exits] == [
        f'revert abi.error_words(buffer, ascii"{msg}")' for msg in ("amount", "fee")]
    jumps = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x56]
    assert [doc["text"][m["start"]:m["end"]] for m in jumps] == ["8", "8"]
    verify_text(temp / "shared.evm", source, doc["text"])
    assert verify(temp / "shared.json", data, source=source)["ok"]

    # The old keyword inside a payload is data. Both branches, their
    # original order and the condition must survive in the two views.
    literal = (init + bytes([second, 0x57]) + packet(b"unless false", dest)
               + b"\x5b" + packet(b"amount", dest) + shared).hex()
    both = artifact(literal)["formal"]
    assert both["reading"].endswith(
        'if (evm.callvalue() != 0) {\n  revert abi.error_words(buffer, ascii"amount")\n'
        '} else {\n  revert abi.error_words(buffer, ascii"unless false")\n}')
    text = both["text"]
    assert 'if (evm.callvalue() != @gas(3, 10) 0) {' in text
    assert text.index('ascii"amount"') < text.index("} else {") < text.index('ascii"unless false"')
    verify_text(temp / "literal.evm", literal, text)
    verify_text(temp / "literal.evm", literal, text.replace('ascii"unless false"', 'ascii"unless true"'), 1)

    # An invalid destination must not borrow the other arm's frame.
    damaged = bytearray.fromhex(source)
    damaged[second - 2] = dest + 1
    changed = artifact(damaged.hex())["formal"]["reading"]
    assert 'ascii"amount"' in changed and 'ascii"fee"' not in changed and 'evm.bad_jump()' in changed


def check_storage_and_constants(temp):
    # A zero test after a stack shuffle consumes a substituted word.
    # The old comparison and both calldata occurrences still have exact
    # links, even for an in-place inversion and an @inline argument.
    source = "600435602435105f50156010575f5ffd5b00"
    data = artifact(source)
    formal = data["formal"]
    rows = formal["certificate"]["rows"]
    assert "if (abi.head(1) < x0)" in formal["reading"]
    for pc, expected in [(2, "abi.head(0)"), (5, "abi.head(1)"), (6, "(abi.head(1) < x0)")]:
        [loc] = [m for m in data["mapping"] if m["role"] == "value" and rows[m["step"]]["pc"] == pc]
        assert formal["reading"][loc["readingStart"]:loc["readingEnd"]] == expected
    assert verify(temp / "inverted.json", data, source=source)["mapping"] == "replayed"
    verify_text(temp / "inverted.evm", source, formal["text"].replace(" < ", " >= "), 1)

    # A four-byte constant used to keep a comparison in its own word.
    # After eliminating that binding, the original comparison and the
    # consuming jump still point at one complete predicate. Check both
    # byte projections and every price. PUSH0 with EQ puts zero on
    # the left. PUSH0 with POP leaves the original flag in place.
    for opcode, positive, inverse in (("14", "==", "!="), ("10", "<", ">="), ("11", ">", "<=")):
        cases = (("5f5015610013", positive, 15, "2"), ("5f50610012", inverse, 14, "2"),
                 ("5f14610012", positive, 14, "3"), ("5f1415610013", inverse, 15, "3"))
        for suffix, op, pc, price in cases:
            source = "6004356312345678" + opcode + suffix + "575f5ffd5b602a5f5260205ff3"
            data = artifact(source)
            formal = data["formal"]
            rows = formal["certificate"]["rows"]
            assert "bool.word" not in formal["text"]
            for site, role in [(8, "value"), (pc, "statement")]:
                [link] = [m for m in data["mapping"]
                          if rows[m["step"]]["pc"] == site and m["role"] == role]
                for view, start, end, arg in (("text", "start", "end", "@use(x0)"),
                                              ("reading", "readingStart", "readingEnd", "abi.head(0)")):
                    assert formal[view].encode()[link[start]:link[end]].decode() == f"(0x12345678 {op} {arg})"
            prices = ["3", "3", "3", "2", price] + (["3"] if pc == 15 else []) + ["3", "10"]
            assert list(payment_spans(formal["text"]).values())[:len(prices)] == prices
            assert verify(temp / "word-test.json", data, source=source)["mapping"] == "replayed"
            verify_text(temp / "word-test.evm", source, formal["text"].replace("3, 2, " + price, "3, 2", 1), 1)

    # Overwritten scratch words keep their charges and point to the
    # first key. Only the surviving writes point at the final assignment.
    first = "60243560043560076020525f5260405f20"
    last = "6020525f5260405f20545f5260605ff3"
    source = first + last
    data = artifact(source)
    formal = data["formal"]
    rows = formal["certificate"]["rows"]
    assert formal["reading"].count("slot.mapping(") == 2
    assert formal["reading"].count("abi.packed_store") == 1
    assert formal["text"].count("memory(30, 0, 64, 6)") == 2
    for pc in (10, 12):
        hits = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]
        assert {m["role"] for m in hits} == {"resource", "value"}
        [key] = [m for m in hits if m["role"] == "value"]
        assert key["origins"][0]["kind"] == "byte-writer"
        assert formal["reading"][key["readingStart"]:key["readingEnd"]].startswith("slot.mapping(7, ")
    assert verify(temp / "overwritten.json", data, source=source)["mapping"] == "replayed"
    verify_text(temp / "overwritten.evm", source,
                formal["text"].replace("memory(3, 32, 32, 0)", "3", 1), 1)
    # A reload before the second pair, or an earlier write outside the
    # overwritten interval, still has its own visible buffer assignment.
    for code in [first + "5f5150" + last, "60243560076040526020604020" + last]:
        assert artifact(code)["formal"]["reading"].count("abi.packed_store") == 2

    # These tests cover the slot spelling, instruction links (including
    # both deferred writes), dynamic prices and the native JSON verifier.
    samples = [
        ("335f52600360205260405f20545f5260205ff3", 1, 0),
        ("6003602052335f5260405f20545f5260405ff3", 1, 0),
        ("5f355f52600360205260405f20602052335f5260405f20545f5260405ff3", 2, 0),
        ("5f355f5260036020523460405f205560405ff3", 1, 0),
        ("5f355f52600360205260405f205c5f5260405ff3", 1, 0),
        ("5f3560025f5260205f2001545f5260205ff3", 0, 1),
        # A 31-byte displacement, a 63-byte read, a later overlapping
        # store and a digest used only as data must not suggest a key.
        ("335f526003601f5260405f20545f5260405ff3", 0, 0),
        ("335f526003602052603f5f20545f5260405ff3", 0, 0),
        ("335f5260036020523460015260405f20545f5260405ff3", 0, 0),
        ("345f52600360205260405f205f5260205ff3", 0, 0),
    ]
    for source, pairs, roots in samples:
        data = artifact(source)
        formal = data["formal"]
        reading = formal["reading"]
        assert reading.count("slot.mapping(") == pairs and reading.count("slot.array(") == roots, reading
        if not (pairs or roots):
            assert "evm.keccak256(" in reading
            continue
        rows = formal["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        hashes = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x20]
        linked = [m for m in hashes if m["role"] == "value"]
        assert len(linked) == pairs + roots
        [price] = [m for m in hashes if m["role"] == "resource"]
        assert price["step"] == linked[-1]["step"]
        assert formal["text"][price["start"]:price["end"]] == f"memory(30, 0, {64 if pairs else 32}, 6)"
        for m in linked:
            view = reading[m["readingStart"]:m["readingEnd"]]
            assert "slot.mapping(" in view or "slot.array(" in view
        assert verify(temp / "slot.json", data, source=source)["ok"]

    for source, exponent, spelling in [
            ("5f355f6101000a90045f5260205ff3", 0, "uint256>(evm.calldataload(0))"),
            ("5f3560a060020a60019003165f5260205ff3", 160, "cast<address>(evm.calldataload(0))")]:
        data = artifact(source)
        formal = data["formal"]
        assert spelling in formal["reading"] and "evm.exp(" not in formal["reading"]
        rows = formal["certificate"]["rows"]
        [loc] = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x0a]
        fee = formal["text"][loc["start"]:loc["end"]]
        assert loc["role"] == "resource" and fee == f"exponent(10, {exponent})"
        changed = formal["text"].replace(fee, "10", 1)
        verify_text(temp / "exponent.evm", source, changed, 1)

    # A single wide PUSH used repeatedly has one reader-visible
    # binding and separate links to the evaluated literal and its fee.
    digits = "a1b2c3d4" * 8
    runtime = "7f" + digits + "805f35065f5280602035066020526040350660405260605ff3"
    data = artifact(runtime)
    formal = data["formal"]
    assert formal["reading"].count("0x" + digits) == 1
    assert formal["reading"].count(" % x0)") == 3
    sites = {m["role"]: m for m in data["mapping"] if m["step"] == 0}
    assert set(sites) == {"value", "resource"}
    for role, expected in (("value", "0x" + digits), ("resource", "3")):
        loc = sites[role]
        assert formal["text"][loc["start"]:loc["end"]] == expected
        assert formal["reading"][loc["readingStart"]:loc["readingEnd"]] == "0x" + digits
    assert verify(temp / "wide.json", data, source=runtime)["ok"]
    for op in ("03", "18"):
        # The alias test cannot be true. Keep the read, branch payment
        # and actual failure action while removing the empty comparison.
        src = "3480" + op + "6008575f5ffd5b00"
        data = artifact(src)
        assert data["formal"]["reading"] == 'let x0 = evm.callvalue();\nrevert hex""'
        assert list(payment_spans(data["formal"]["text"]).values()) == ["3", "3", "3", "10", "2", "2"]
        assert verify(temp / "self-test.json", data, source=src)["ok"]


def check_forwarded_replies(temp):
    # Check the native producer's copy/exit price boundaries and mapping
    # after replacing the terminal scratch write with a strict byte slice.
    for source, action, start, prices in [
        ("3d6000803e3d6000fd", "revert", 4, ("3", "3", "3")),
        ("3d5f5f3e3d5ff3", "return", 3, ("2", "2", "2")),
        ("3d6100005f3e3d62000000f3", "return", 5, ("3", "2", "3")),
    ]:
        data = artifact(source)
        formal = data["formal"]
        expected = f"{action} slice(evm.returndata(), 0, x0)"
        assert formal["reading"] == f"let x0 = evm.returndatasize();\n{expected}"
        rows = formal["certificate"]["rows"]
        costs = ["reply_range(3, 0, 0, x0, 3)", "2", prices[2], "memory(0, 0, x0, 0)"]
        assert list(payment_spans(formal["text"]).values()) == list(prices[:2]) + costs
        assert len(rows) == 7 and rows[3]["pc"] == start and rows[3]["opcode"] == 0x3e
        assert {m["step"] for m in data["mapping"]} == set(range(7))
        links = sorted((m for m in data["mapping"] if m["role"] == "resource"), key=lambda m: m["step"])
        assert [r["step"] for r in links] == [1, 2, 3, 4, 5]
        assert [formal["text"][m["start"]:m["end"]] for m in links] == list(prices[:2]) + costs[:-1]
        assert verify(temp / "forward.json", data, source=source)["ok"]
        verify_text(temp / "forward.evm", source, formal["text"])
        for other in ("reply_range(3, 1, 0, x0, 3)", "reply_range(3, 0, 0, x0, 0)"):
            verify_text(temp / "forward.evm", source, formal["text"].replace(costs[0], other), 1)
    for source in ("3d60015f3e3d5ff3", "3d5f60013e3d5ff3", "3d5f803e385ffd", "60015f5f3e3d5ff3"):
        # Distinct input offset, destination, exit length or nonzero copy length.
        assert "buffer = overlay(" in cli(source).decode()
    # The zero-width copy still performs its strict bounds check. It
    # never transfers the reply to the initially empty buffer.
    source = "5f5f5f3e3d5ff3"
    empty = artifact(source)["formal"]
    assert empty["reading"] == "return bytes.zeros(evm.returndatasize())"
    assert "reply_range(3, 0, 0, 0, 3)" in empty["text"]
    verify_text(temp / "zero-copy.evm", source, empty["text"])


def check_paired_addresses():
    # The pair proof covers evaluation. Check native address spelling,
    # caller prices, and both sets of MLOAD locations in the artifact.
    start = (Path(__file__).parent / "Fixtures/shared-scalars.hex").read_text().strip()
    assert start.endswith("00")

    def load(i):
        return f"61{96 + 32 * i:04x}51"

    pairs = "".join(load(i) + load(i + 1) + "80558055" for i in range(0, 48, 2))
    singles = "".join(load(i) + "8055" for i in range(48, 64))
    source = start[:-2] + "365f5f37" + pairs + singles + "00"
    packet = artifact(source)
    doc = packet["formal"]
    rows = doc["certificate"]["rows"]
    [reader] = [f for f in doc["certificate"]["functions"] if len(f["calls"]) == 24]
    body = reader["body"]
    text = doc["text"][body["start"]:body["end"]]
    assert text.count("memory(") == 1 and "@gas(3, memory(3, x2, 32, 0))" in text
    links = [m for m in packet["mapping"] if body["start"] <= m["start"] < body["end"]
             and rows[m["step"]]["opcode"] == 0x51]
    assert len(links) == len({m["step"] for m in links}) == 48
    raw = bytes.fromhex(source)
    for i, call in enumerate(reader["calls"]):
        a, b = 96 + 64 * i, 128 + 64 * i
        assert doc["reading"][call["readingStart"]:call["readingEnd"]] == (
            f"f{reader['id']}(buffer, {a}, {b})")
        assert doc["text"][call["start"]:call["end"]] == (
            f"f{reader['id']}(@gas(3, memory(3, {a}, 32, 0)) buffer, {a}, {b})")
        for j, addr in enumerate((a, b)):
            link = links[2 * i + j]
            pc = rows[link["step"]]["pc"]
            assert raw[pc - 3:pc] == b"\x61" + addr.to_bytes(2, "big")
            assert link["role"] == "value" and link["precision"] == "direct"
            target = f"unpack_bytes<uint256>(slice_zero_padded(x0, x{j+1}, 32))"
            assert doc["text"][link["start"]:link["end"]] == target
            assert doc["reading"][link["readingStart"]:link["readingEnd"]] == target


def check_private_image():
    # The first call has no spare name below x1. Check that its private
    # image is installed inside the RHS and later calls remain direct.
    code = bytearray()
    for _ in range(16):
        base = len(code)
        code.extend(bytes.fromhex(f"341561{base+19:04x}5760116020526021602261{base+24:04x}56"))
        code.extend(bytes.fromhex("5b604160425b5560605fa0"))
    packet = artifact(code.hex() + "00")
    doc = packet["formal"]
    [helper] = doc["certificate"]["functions"]
    body = helper["body"]
    calls = helper["calls"]
    assert len(calls) == 16
    first = calls[0]
    reading = doc["reading"]
    assert reading[:first["readingStart"]].endswith("let (x1, x2) = {\n  let (x1..x3) = ")
    assert reading[first["readingEnd"]:].startswith(";\n  buffer = x3;\n  (x1, x2)\n};")
    assert all(reading[c["readingStart"]:c["readingEnd"]] == "f0(buffer, x0)" for c in calls)
    assert all(reading[c["readingEnd"]:].startswith(";\nbuffer = ") for c in calls[1:])
    rows = doc["certificate"]["rows"]
    assert {m["step"] for m in packet["mapping"]} == set(range(len(rows)))
    for opcode, term in [(0x57, "(x1 == 0)"), (0x52, "overlay(x0, 32,")]:
        links = [m for m in packet["mapping"] if body["start"] <= m["start"] < body["end"]
                 and m["role"] == "statement" and rows[m["step"]]["opcode"] == opcode]
        assert len(links) == len({m["step"] for m in links}) == 16
        for m in links:
            assert term in doc["text"][m["start"]:m["end"]]
            assert term in reading[m["readingStart"]:m["readingEnd"]]


def check_shared_decisions(temp):
    # A local memory read supplies a second, independently priced
    # decision. Each occurrence has different names in its caller.
    code = bytearray()

    def forward(op):
        code.extend([0x61, 0, 0, op])
        return len(code) - 3

    def label(pos):
        code[pos:pos + 2] = len(code).to_bytes(2, "big")
        code.append(0x5B)

    for i in range(12):
        code.extend([0x60, 4 + 4*i, 0x35, 0x80])
        yes = forward(0x57)
        code.extend(bytes.fromhex("806023015180"))
        loaded = forward(0x57)
        code.extend(bytes.fromhex("600301"))
        inner = forward(0x56)
        label(loaded)
        code.extend(bytes.fromhex("600401"))
        label(inner)
        outer = forward(0x56)
        label(yes)
        code.extend(bytes.fromhex("6004"))
        label(outer)
        code.extend(bytes.fromhex("01600155"))
    source = code.hex() + "00"
    assert source == (Path(__file__).parent / "Fixtures/shared-decisions.hex").read_text().strip()
    data = artifact(source)
    doc = data["formal"]
    [helper] = doc["certificate"]["functions"]
    start, end = helper["body"]["start"], helper["body"]["end"]
    body = doc["text"][start:end]
    assert body.count("if (") == 2 and "memory(3, x2, 32, 0)" in body
    assert len(helper["calls"]) == 12
    rows = doc["certificate"]["rows"]
    locations = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x51]
    assert len(locations) == len({m["step"] for m in locations}) == 12
    assert all(start <= m["start"] < m["end"] <= end for m in locations)
    assert len({(m["start"], m["end"]) for m in locations}) == 1
    assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
    verify_text(temp / "nested.evm", source, doc["text"])
    verify_text(temp / "nested.evm", source, doc["text"].replace("memory(3, x2", "memory(3, x1"), 1)


def check_guarded_images(temp):
    # Check integration with the emitted code, price positions and
    # independent text replay, including an unaligned overlapping write.
    def guarded(before, failed="5f5ffd"):
        start = before + "3415"
        jump = len(start + failed) // 2 + 4
        return start + "61" + f"{jump:04x}" + "57" + failed + "5b"

    init = "6080604052"
    use = "6040515f5500"
    for between, literal in [
        ("5f5450", True), ("60043550", True), ("33606052", True),
        ("33605f52", False), ("33602052", True), ("33602152", False),
        ("33605f53", False), ("33606053", True), ("33603f53", True),
        ("3360043552", False), ("5f5f5f5f5f5f5af150", True),
        ("602060405f5f5f5f5af150", False),
    ]:
        src = guarded(init) + between + use
        data = artifact(src)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        assert ("evm.sstore(0, 128)" in doc["reading"]) == literal
        assert ("abi.cursor(buffer)" in doc["reading"]) != literal
        assert "memory(3, 64, 32, 0)" in doc["text"]
    # A returning arm may overwrite the slot. A reverting arm cannot
    # affect the value observed at the following store.
    fallthrough = guarded(init, "33604052") + use
    assert "abi.cursor(buffer)" in artifact(fallthrough)["formal"]["reading"]
    closed = guarded(init, "336040525f5ffd") + use
    assert "evm.sstore(0, 128)" in artifact(closed)["formal"]["reading"]

    source = guarded("60a5602052" + init) + "602051604051015f5500"
    doc = artifact(source)["formal"]
    assert "evm.sstore(0, 293)" in doc["reading"]
    assert "evm.sstore(0, 293)" in doc["text"]
    verify_text(temp / "known-words.evm", source, doc["text"])
    changed = doc["text"].replace("evm.sstore(0, 293)", "evm.sstore(0, 292)", 1)
    verify_text(temp / "wrong-word.evm", source, changed, code=1)

    # The fixed verifier checks both the price and these exact native
    # projections. Byte 95 is the low byte of the word at 64.
    for change, value, fee in [
        ("611234605f53", 52, "memory(3, 95, 1, 0)"),
        ("6042603f52", 17024, "memory(3, 63, 32, 0)"),
        ("6001605f605e5e", 32896, "ranges(3, 94, 95, 1, 3)"),
    ]:
        code = guarded(init) + change + use
        data = artifact(code)
        doc = data["formal"]
        assert fee in doc["text"]
        assert f"evm.sstore(0, {value})" in doc["reading"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(doc["certificate"]["rows"])))
        verify_text(temp / "patched.evm", code, doc["text"])
        changed = doc["text"].replace(f"evm.sstore(0, {value})", "evm.sstore(0, 128)", 1)
        verify_text(temp / "stale.evm", code, changed, code=1)

    # The source interval [32,128) overlaps the destination [64,160).
    # Byte 96 receives the original word at 64. The source word at 32
    # is initially zero, unless an unknown value was stored there.
    for word, expected in [("", "0"), ("33602052", "abi.cursor(buffer)")]:
        code = guarded(init + word + "6081606052") + "6060602060405e6040515f5560605160015500"
        doc = artifact(code)["formal"]
        assert f"evm.sstore(0, {expected})" in doc["reading"]
        assert "evm.sstore(1, 128)" in doc["reading"]
        assert "ranges(3, 64, 32, 96, 3)" in doc["text"]
        verify_text(temp / "overlapping-copy.evm", code, doc["text"])

    # The native reader can recover a load across the seam at 96.
    # A forty-byte overlapping copy needs only its first two source
    # bytes to recover the word at 64. Both range charges stay intact.
    first = "6001604052"
    pair = first + "5f606052"
    for state, expected in ((pair, True), (first, True), (first + "33606053", False)):
        read = artifact(guarded(state) + "6041515f5500")["formal"]
        assert ("evm.sstore(0, 256)" in read["reading"]) == expected
        assert "memory(3, 65, 32, 0)" in read["text"]
        code = guarded(state) + "6028605f605e5e" + use
        doc = artifact(code)["formal"]
        assert ("evm.sstore(0, 256)" in doc["reading"]) == expected
        assert ("abi.cursor(buffer)" in doc["reading"]) != expected
        assert "ranges(3, 94, 95, 40, 3)" in doc["text"]
        verify_text(temp / "copy-seam.evm", code, doc["text"])

    # An empty range pays for MCOPY but cannot overwrite a cell, even
    # with unknown endpoints. A dynamic length can overwrite the last
    # byte at 95. With only the source unknown, respect the exact end.
    for move, known in [
        ("5f600160515e", True), ("5f33345e", True),
        ("365f60605e", True), ("365f605f5e", False),
        ("6040335f5e", True), ("6041335f5e", False),
    ]:
        code = guarded(first) + move + use
        data = artifact(code)
        doc = data["formal"]
        assert ("evm.sstore(0, 1)" in doc["reading"]) == known
        assert ("abi.cursor(buffer)" in doc["reading"]) != known
        assert doc["text"].count("ranges(3,") == 1
        assert {m["step"] for m in data["mapping"]} == set(range(len(doc["certificate"]["rows"])))

    # Two unaligned stores compete with seven independent words.
    # Keep the earlier cursor under the bounded observation budget,
    # without dropping either charge at address 64.
    offsets = [160] + [164 + 32 * i for i in range(7)]
    stores = "".join(f"5f61{pos:04x}52" for pos in offsets)
    code = guarded(init) + stores + use
    doc = artifact(code)["formal"]
    assert "evm.sstore(0, 128)" in doc["reading"]
    assert doc["text"].count("memory(3, 64, 32, 0)") == 2
    verify_text(temp / "overlapping-words.evm", code, doc["text"])

    # Preserve the observable operations even if the later load folds.
    code = guarded(init) + "5a5f555f60015d333b50" + use
    doc = artifact(code)["formal"]
    for op in ("evm.gas(", "evm.tstore(", "evm.extcodesize("):
        assert doc["reading"].count(op) == 1
    assert doc["reading"].count("evm.sstore(") == 2
    assert "evm.sstore(0, 128)" in doc["reading"]
    verify_text(temp / "world-reads.evm", code, doc["text"])


def check_scalar_helpers(temp):
    # Twelve callers have distinct argument names. Only the first price
    # list belongs at the use, with all subsequent prices in the body.
    source = "".join(
        f"60{4 + i*4:02x}35" + "".join(f"8060{n:02x}01" for n in range(5, 10)) +
        "".join(f"60{n:02x}55" for n in range(6))
        for i in range(12)) + "00"
    assert source == (Path(__file__).parent / "Fixtures/shared-scalars.hex").read_text().strip()
    data = artifact(source)
    doc = data["formal"]
    assert doc["reading"].startswith("fn f0(x0: uint256) -> (uint256*4) {")
    assert "buffer" not in doc["reading"]
    [block] = doc["certificate"]["functions"]
    assert len(block["calls"]) == 12
    for pos in block["calls"]:
        actual = doc["reading"][pos["readingStart"]:pos["readingEnd"]]
        price = doc["text"][pos["start"]:pos["end"]]
        assert re.fullmatch(r"f0\(x\d+\)", actual)
        assert price == actual.replace("f0(", "f0(@gas(3, 3, 3) ")
    verify_text(temp / "scalar.evm", source, doc["text"])
    wrong = doc["text"].replace("f0(@gas(3, 3, 3)", "f0(@gas(3, 3, 4)", 1)
    verify_text(temp / "wrong-scalar.evm", source, wrong, code=1)


def check_recovered_words(temp):
    # The proofs establish equality for all inputs. Here we check that
    # scheduling finds the shape, that the codec survives text replay,
    # and that the original charge or value still has an artifact span.
    def inspect(source):
        data = artifact(source)
        doc = data["formal"]
        assert doc["status"] == "certified"
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        return doc, [(rows[m["step"]]["opcode"], m["role"],
                      doc["text"][m["start"]:m["end"]],
                      doc["reading"][m["readingStart"]:m["readingEnd"]])
                     for m in data["mapping"]]

    for bias, name in [(31, "ceil32"), (63, "dynamic_size")]:
        for before, after in [("", ""), ("90", ""), ("", "90"), ("90", "90")]:
            source = f"5f3560{bias:02x}" + before + "015f50601f19" + after + "165f5260205ff3"
            doc, links = inspect(source)
            term = f"abi.{name}(evm.calldataload(0))"
            assert doc["reading"] == f"return pack_bytes<uint256>({term})"
            assert {op for op, role, _, view in links if role == "value" and view == term} == {1, 0x16}
            assert [op for op, role, fee, _ in links
                    if role == "resource" and op in (1, 0x19, 0x16) and fee == "3"] == [1, 0x19, 0x16]
        verify_text(temp / "alignment.evm", source, doc["text"])
    for source in ("5f35601e015f50601f19165f5260205ff3", "5f35603f015f50601e19165f5260205ff3"):
        assert "evm.not(" in inspect(source)[0]["reading"]

    source = "5f358060043501600a565b035f5500"
    doc, _ = inspect(source)
    assert "evm.sstore(0, abi.head(0))" in doc["reading"]
    assert [r["pc"] for r in doc["certificate"]["rows"]][7:10] == [9, 10, 11]
    assert " + " in inspect("5f3560203560043501600c565b035f5500")[0]["reading"]
    assert "evm.bad_jump()" in inspect("5f358060043501600b565b035f5500")[0]["reading"]

    for middle, safe in [("348260200152", True), ("346020830352", True),
                         ("348260100160100152", True), ("3482601f0152", False),
                         ("34601f830352", False), ("3460203552", False)]:
        source = "5f358051" + middle + "8151035f5500"
        doc, links = inspect(source)
        reads = [(role, full) for op, role, full, _ in links if op == 0x51]
        # The first read sees pristine memory, even at a dynamic address.
        # An overlapping store still forces the second read at runtime.
        payment = ("resource", "memory(3, x0, 32, 0)")
        assert doc["text"].count(payment[1]) == 2
        assert ("evm.sstore(0, 0)" in doc["reading"]) == safe
        if safe:
            assert reads == [payment, payment]
        else:
            assert reads == [payment, ("value", "unpack_bytes<uint256>(slice_zero_padded(buffer, x0, 32))")]
            assert " - 0)" not in doc["text"]

    for dst in (95, 96):
        source = f"3460405260205f60{dst:02x}396040515f5260205ff3"
        doc, links = inspect(source)
        assert (doc["reading"] == "return pack_bytes<uint256>(evm.callvalue())") == (dst == 96)
        assert any(op == 0x39 and role == "resource" for op, role, _, _ in links)


def check_guard_exits(data, paired):
    # A conjunction can share a single textual failure. Both jumps must
    # still point to their own predicates, and each rejection keeps its PC.
    doc = data["formal"]
    rows = doc["certificate"]["rows"]
    def sites(opcode):
        return sorted((m for m in data["mapping"] if rows[m["step"]]["opcode"] == opcode
                       and m["role"] == "statement"), key=lambda m: m["step"])

    jumps, exits = sites(0x57), sites(0xfd)
    assert len(exits) == len(jumps) == sum(row["opcode"] == 0xfd for row in rows)
    assert len({rows[m["step"]]["pc"] for m in exits}) == len(exits)
    for m in exits:
        assert m["origins"][0]["pc"] == rows[m["step"]]["pc"]
    for view, start, end in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
        spans = {(m[start], m[end]) for m in exits}
        assert len(spans) == (1 if paired else len(exits))
        assert doc[view].count("revert") == len(spans)
        assert all(doc[view][lo:hi] == 'revert hex""' for lo, hi in spans)
    if paired:
        first, second = jumps
        assert first["step"] < exits[0]["step"] < second["step"] < exits[1]["step"]
        assert first["end"] < second["start"]
        assert doc["reading"][first["readingEnd"]:second["readingStart"]] == " && "


def check_repeated_checks(temp):
    # A forwarded native read has a distinct fee at its old position
    # and a reference to the earlier local. A state change still runs.
    for source, name, pc in [("3333015f5500", "caller", 1), ("4242015f5500", "timestamp", 1),
                             ("335f55335f5500", "caller", 3)]:
        data = artifact(source)
        doc = data["formal"]
        assert doc["reading"].count("evm." + name + "()") == 1
        rows = doc["certificate"]["rows"]
        links = {m["role"]: m for m in data["mapping"] if rows[m["step"]]["pc"] == pc}
        assert set(links) == {"resource", "value"}
        raw = doc["text"]
        charge, use = links["resource"], links["value"]
        assert raw[use["start"]:use["end"]] == "x0"
        assert payment_spans(raw)[charge["start"], charge["end"]] == "2"
        assert doc["reading"].count("evm.sstore(") == (2 if pc == 3 else 1)
        verify_text(temp / "reuse.evm", source, raw)
        verify_text(temp / "reuse.evm", source, raw[:charge["start"]] + "3" + raw[charge["end"]:], 1)

    # An ordinary call can discard its status. An expression that keeps
    # the status binds both results as one group. Check that the native
    # export preserves the point where the caller is sampled after each.
    for opcode, name in [("f1", "call"), ("f2", "callcode"), ("f4", "delegatecall"), ("fa", "staticcall")]:
        args = "5f" * (5 if opcode in ("f1", "f2") else 4) + "6004"
        for gas, drop, consume in [("61afc8", "50", "01"), ("5a", "", "0101")]:
            start = "33" + args + gas + opcode + drop
            source = start + "33" + consume + "5f5500"
            data = artifact(source)
            doc = data["formal"]
            raw = doc["text"]
            assert doc["reading"].count("evm.caller()") == 1
            assert ("evm.gas()" in raw) == (gas == "5a")
            rows = doc["certificate"]["rows"]
            spans = {m["role"]: m for m in data["mapping"] if rows[m["step"]]["pc"] == len(start) // 2}
            assert set(spans) == {"resource", "value"}
            fee, value = spans["resource"], spans["value"]
            assert raw[value["start"]:value["end"]] == "x0"
            assert raw[fee["start"]:fee["end"]] == "2"
            assert raw.index("evm." + name + "_into(") < fee["start"] < raw.index("evm.sstore(")
            verify_text(temp / "after-call.evm", source, raw)
            verify_text(temp / "after-call.evm", source, raw[:fee["start"]] + "3" + raw[fee["end"]:], 1)

    # Both entry samples read zero. After folding the sum, the two
    # bytecode sites still own distinct prices before the actual store.
    source = "3d3d015f5500"
    data = artifact(source)
    doc = data["formal"]
    raw, rows = doc["text"], doc["certificate"]["rows"]
    assert doc["reading"] == "evm.sstore(0, 0);\nstop"
    assert "evm.returndatasize()" not in raw
    prices = payment_spans(raw)
    assert list(prices.values()) == ["2", "2", "3", "2"]
    assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
    for pc, span in enumerate(list(prices)[:2]):
        assert (rows[pc]["pc"], rows[pc]["opcode"], rows[pc]["gas"]) == (pc, 0x3d, 2)
        [fee] = [m for m in data["mapping"] if m["step"] == pc]
        assert fee["role"] == "resource" and (fee["start"], fee["end"]) == span
        assert fee["origins"] == [{"kind": "gas-checkpoint", "pc": pc, "hirIndex": pc, "start": pc, "end": pc+1}]
        assert doc["reading"][fee["readingStart"]:fee["readingEnd"]] == "evm.sstore(0, 0)"
        verify_text(temp / "entry-reply.evm", source, raw[:span[0]] + "3" + raw[span[1]:], 1)
    verify_text(temp / "entry-reply.evm", source, raw)
    shifted = copy.deepcopy(data)
    next(m for m in shifted["mapping"] if m["step"] == 1)["origins"][0]["pc"] = 0
    verify(temp / "entry-reply.json", shifted, 1, source)

    # Keep both mutable reads. A DELEGATECALL can replace the entire
    # reply even with a zero-width output view, so it separates samples.
    for opcode, name in [("5a", "gas"), ("47", "selfbalance"), ("3d", "returndatasize")]:
        read = "evm." + name + "()"
        if opcode != "3d":
            assert artifact(opcode * 2 + "015f5500")["formal"]["text"].count(read) == 2
        call = opcode + "5f5f5f5f600461afc8f450" + opcode + "015f5500"
        data = artifact(call)
        doc = data["formal"]
        raw, rows = doc["text"], doc["certificate"]["rows"]
        assert raw.count(read) == doc["reading"].count(read) == 2
        first, last = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == int(opcode, 16)]
        assert first["end"] < raw.index("evm.delegatecall_into(") < last["start"]
        for pc, m in [(0, first), (12, last)]:
            assert rows[m["step"]]["pc"] == pc and m["role"] == "value"
            assert m["origins"][0]["pc"] == m["origins"][0]["hirIndex"] == pc
            assert raw[m["start"]:m["end"]] == doc["reading"][m["readingStart"]:m["readingEnd"]] == read
        verify_text(temp / "mutable-read.evm", call, raw[:last["start"]] + "x0" + raw[last["end"]:], 1)

    # Four initial zeros supply the two views. The next length is
    # sampled after DELEGATECALL. Even a zero-length copy at offset 1
    # can fail before the final length sample pays its own 2 gas.
    source = "3d3d3d3d335af4503d5f60015f3e3d015f5260205ff3"
    data = artifact(source)
    doc = data["formal"]
    raw, rows = doc["text"], doc["certificate"]["rows"]
    assert doc["reading"].count("evm.returndatasize()") == 1
    assert doc["reading"].endswith("let x5 = evm.returndatasize();\nreturn pack_bytes<uint256>((x5 + x5))")
    by_pc = {(rows[m["step"]]["pc"], m["role"]): m for m in data["mapping"]}
    prices = payment_spans(raw)
    for pc in [0, 1, 2, 3, 14]:
        fee = by_pc[pc, "resource"]
        assert fee["origins"][0]["pc"] == pc and prices[fee["start"], fee["end"]] == "2"
    call, actual, bounds = by_pc[6, "statement"], by_pc[8, "value"], by_pc[13, "resource"]
    paid, use = by_pc[14, "resource"], by_pc[14, "value"]
    assert call["end"] < actual["start"] < bounds["start"] < paid["start"] < use["start"]
    assert prices[bounds["start"], bounds["end"]] == "reply_range(3, 0, 1, 0, 3)"
    for view, start, end in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
        assert doc[view][actual[start]:actual[end]] == "evm.returndatasize()"
        assert doc[view][use[start]:use[end]] == "x5" and doc[view][use[end]:].startswith(" + x5")
    verify_text(temp / "copy-price.evm", source, raw)
    for m, replacement in [(bounds, "reply_range(3, 0, 0, 0, 3)"), (paid, "3"), (use, "0")]:
        verify_text(temp / "copy-price.evm", source, raw[:m["start"]] + replacement + raw[m["end"]:], 1)

    # The same caller cannot be strictly less or greater than itself.
    # A retired continuation has no executable SSTORE or source links.
    # The non-strict and unproven cases still include the real effect.
    for test, result in [("333310", False), ("333311", False), ("333314", True),
                         ("333410", None), ("5a5a10", None)]:
        source = test + "6009575f5ffd5b60345f5500"
        data = artifact(source)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        assert ("evm.sstore(" in doc["reading"]) == (result is not False)
        assert any(row["pc"] == 13 for row in rows) == (result is not False)
        assert any(row["pc"] == 8 for row in rows) == (result is not True)
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        if result is False:
            assert doc["reading"].endswith('revert hex""')
            assert [row["pc"] for row in rows] == [0, 1, 2, 3, 5, 6, 7, 8]
            assert list(payment_spans(doc["text"]).values()) == ["2", "3", "3", "10", "2", "2"]
        verify_text(temp / "guard-exit.evm", source, doc["text"])

    # The implication proof is independent of bytecode layout. Check
    # that native projection preserves the second JUMPI as a separate
    # price and drops only the unreachable exit or continuation.
    for first, second, outcome in [
        ("10", "1415", True), ("10", "1115", True), ("14", "1015", True),
        ("10", "14", False), ("10", "11", False),
        ("10", "12", None), ("12", "1015", None),
    ]:
        prefix = "34368181" + first + "61000c575f5ffd5b8181" + second
        target = len(prefix) // 2 + 7
        source = prefix + f"61{target:04x}575f5ffd5b015f5500"
        data = artifact(source)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        jumps = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x57]
        [before, after] = sorted(jumps, key=lambda m: m["step"])
        assert rows[before["step"]]["pc"] == 8 and before["role"] == "statement"
        assert rows[after["step"]]["pc"] == target - 4
        assert after["role"] == ("statement" if outcome is None else "resource")
        assert ("evm.sstore(" in doc["reading"]) == (outcome is not False)
        assert any(r["opcode"] == 0x55 for r in rows) == (outcome is not False)
        assert {r["pc"] for r in rows if r["opcode"] == 0xfd} == (
            {11} if outcome is True else {11, target - 1})
        assert not any(line.strip() == "();" for line in doc["reading"].splitlines())
        if outcome is not None:
            start, end = after["start"], after["end"]
            assert payment_spans(doc["text"])[start, end] == "10"
            verify_text(temp / "guard-order.evm", source,
                        doc["text"][:start] + "9" + doc["text"][end:], 1)
        verify_text(temp / "guard-order.evm", source, doc["text"])

    # Same predicate, same pure computation under fresh names, and
    # the same unmodified memory word. A different mask or an intervening
    # write invalidates the inference, even when the read uses the same address.
    for source, expected in [
        ("5f3560203581811415610010575f5ffd5b8181141561001c575f5ffd5b505000", "implied"),
        ("5f3560203581811415610010575f5ffd5b908181141561001d575f5ffd5b505000", "implied"),
        ("5f356020358160ff168160ff161415610016575f5ffd5b8160ff168160ff161415610028575f5ffd5b505000", "implied"),
        ("5f356020358160ff168160ff161415610016575f5ffd5b8160ff168160fe161415610028575f5ffd5b505000", "paired"),
        ("5f356020355f525f518114610012575f5ffd5b5f51811461001e575f5ffd5b5000", "implied"),
        ("5f356020355f525f518114610012575f5ffd5b60015f525f518114610022575f5ffd5b5000", "paired"),
        ("5f358054811461000d575f5ffd5b335f558054811461001c575f5ffd5b5000", "separate"),
    ]:
        implied = expected == "implied"
        data = artifact(source)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        [first, second] = sorted((m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x57),
                                 key=lambda m: m["step"])
        assert first["role"] == "statement"
        assert second["role"] == ("resource" if implied else "statement")
        check_guard_exits(data, paired=expected == "paired")
        if implied:
            assert payment_spans(doc["text"])[second["start"], second["end"]] == "10"
        verify_text(temp / "guards.evm", source, doc["text"])


def check_bounded_words(temp):
    # A 32-byte read at 64 can ignore a write starting at 96, but not
    # at 95. Without an upper bound, base+96 can also wrap back to 64.
    for middle, can_forward in [
        ("333460ff1660600152", True), ("333460ff16605f0152", False),
        ("333460600152", False),
        ("60205f3460ff1660600137", True), ("60205f3460ff16605f0137", False),
        ("34603f165f5f37", True), ("34607f165f5f37", False),
    ]:
        source = "6060604052" + middle + "60405160025500"
        packet = artifact(source)
        doc = packet["formal"]
        assert ("evm.sstore(2, 96)" in doc["reading"]) == can_forward
        assert ("abi.cursor(buffer)" in doc["reading"]) != can_forward
        assert doc["text"].count("memory(3, 64, 32, 0)") == 2
        rows = doc["certificate"]["rows"]
        [pc] = [r["pc"] for r in rows if r["pc"] > 4 and r["opcode"] in (0x37, 0x52)]
        [link] = [m for m in packet["mapping"] if rows[m["step"]]["pc"] == pc]
        fees = payment_spans(doc["text"])
        [fee] = [v for v in fees.values() if v.startswith(("memory(3, x", "memory(3, 0, x"))]
        if can_forward:
            assert link["role"] == "resource" and fees[link["start"], link["end"]] == fee
        else:
            assert link["role"] == "statement" and "overlay" in doc["text"][link["start"]:link["end"]]
        verify_text(temp / "bounded-writes.evm", source, doc["text"])

    # In the other direction the incoming word has a variable address.
    # Keep both paid memory checkpoints even when its value is forwarded.
    for offset, store, forwarded in [
        (96, "60015f53", True), (96, "6001606053", False),
        (32, "60205f5f37", True), (31, "60205f5f37", False),
    ]:
        source = f"3460ff1660{offset:02x}0180339052" + store + "515f5500"
        doc = artifact(source)["formal"]
        assert ("unpack_bytes" in doc["reading"]) != forwarded
        assert doc["text"].count("memory(3, x2, 32, 0)") == 2
        verify_text(temp / "bounded-read.evm", source, doc["text"])

    # Only the implied guards can collapse to prices. Dropping a price
    # must still fail canonical replay, even though it is absent in reading.
    for source, roles in [
        ("3460ff81111561000d575f5ffd5b600281101561001a575f5ffd5b"
         "61ffff811115610028575f5ffd5b801515610033575f5ffd5b5f5500",
         ["statement", "statement", "resource", "resource"]),
        ("3461ffff81111561000e575f5ffd5b60ff81111561001b575f5ffd5b5f5500", ["statement", "statement"]),
        ("34600181111561000d575f5ffd5b801515610018575f5ffd5b5f5500", ["statement", "statement"]),
    ]:
        data = artifact(source)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        jumps = sorted((m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x57),
                       key=lambda m: m["step"])
        assert [m["role"] for m in jumps] == roles
        check_guard_exits(data, paired=True)
        verify_text(temp / "bounds.evm", source, doc["text"])
        for m in jumps:
            if m["role"] == "resource":
                raw = doc["text"]
                assert raw[m["start"]:m["end"]] == "10"
                verify_text(temp / "bounds.evm", source, raw[:m["start"]] + "9" + raw[m["end"]:], 1)


def check_buffer_rewrites(temp):
    # The proofs cover execution. Check the exported text, occurrence
    # order, retained writers and distinct links for equal gas charges.
    def sites(data, pc):
        rows = data["formal"]["certificate"]["rows"]
        return [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]

    def price(data, pc, expected):
        [m] = [m for m in sites(data, pc) if m["role"] == "resource"]
        assert m["origins"][0]["kind"] == "gas-checkpoint"
        span = (m["start"], m["end"])
        assert payment_spans(data["formal"]["text"])[span] == expected
        return span

    entry = "6060604052"
    word = "memory(3, 64, 32, 0)"
    source = entry + "60405160025500"
    data = artifact(source)
    doc = data["formal"]
    assert doc["reading"] == "evm.sstore(2, 96);\nstop"
    assert "buffer" not in doc["text"]
    assert price(data, 4, word) < price(data, 7, word)
    assert len(sites(data, 4)) == len(sites(data, 7)) == 1
    verify_text(temp / "constant.evm", source, doc["text"])
    verify_text(temp / "underpaid.evm", source, doc["text"].replace(word, "3", 1), 1)

    # The closed evaluator, structured lifting across a label, and a
    # final packed return use different native paths. Verify the bytes
    # and independent charges, including the surviving source of AND.
    for label in ("", "5b"):
        prefix = "6080604052" + label + "604051610e1d01601f19601f820116"
        for effect, result in [("5f5500", "evm.sstore(0, 3744);\nstop"),
                               ("60405260206040f3", "return pack_bytes<uint256>(3744)"),
                               ("60405260206040fd", "revert pack_bytes<uint256>(3744)")]:
            code = prefix + effect
            packet = artifact(code)
            doc = packet["formal"]
            assert doc["reading"] == result
            assert result in doc["text"]
            assert {m["step"] for m in packet["mapping"]} == set(range(len(doc["certificate"]["rows"])))
            verify_text(temp / "alignment.evm", code, doc["text"])
            verify_text(temp / "wrong-alignment.evm", code, doc["text"].replace("3744", "3776"), 1)
            if label and effect == "5f5500":
                assert price(packet, 4, word) < price(packet, 5, "1") < price(packet, 8, word)
                assert price(packet, 15, "3") < price(packet, 19, "3") < price(packet, 20, "3")
                [mask] = [m for m in sites(packet, 20) if m["role"] == "value"]
                assert doc["reading"][mask["readingStart"]:mask["readingEnd"]] == "3744"
    dependent = "60806040525b6040513401601f19601f8201165f5500"
    packet = artifact(dependent)
    assert "(evm.callvalue() + 159) & evm.not(31)" in packet["formal"]["reading"]
    assert price(packet, 4, word) < price(packet, 8, word)
    verify_text(temp / "dynamic-alignment.evm", dependent, packet["formal"]["text"])

    # Exact LOG windows consume a word or byte. Verify the real field,
    # the entire same-step memory charge and the original topic order.
    for count in range(5):
        topics = "".join(f"60{i:02x}" for i in range(count, 0, -1))
        args = "".join(f", {i}" for i in range(1, count + 1))
        for store, width in (("52", 32), ("53", 1)):
            code = f"346061{store}{topics}60{width:02x}6061a{count}00"
            packet = artifact(code)
            view = packet["formal"]["reading"]
            value = f"pack_bytes<uint{8 * width}>(evm.callvalue())"
            log = f"evm.log{count}({value}{args})"
            assert view == log + ";\nstop"
            price(packet, 3, f"memory(3, 97, {width}, 0)")
            [field] = [m for m in sites(packet, 3) if m["role"] == "value"]
            [event] = sites(packet, 8 + 2 * count)
            assert field["origins"][0]["kind"] == "word-writer" and field["precision"] == "conservative"
            assert event["role"] == "statement" and event["precision"] == "direct"
            assert view[field["readingStart"]:field["readingEnd"]] == value
            assert view[event["readingStart"]:event["readingEnd"]] == log
    # A shifted window, an extra byte, or a later input-dependent
    # memory read must retain the real image and the borrowed view.
    for tail in ("60206062a000", "60216061a000", "60206061a05f35515f5500"):
        view = artifact("34606152" + tail)["formal"]["reading"]
        assert "overlay(" in view and "evm.emit0(buffer.view(" in view

    # This cursor was folded to zero. Both identical memory prices
    # remain ordered and the writer owns the visible packed field.
    code = "60805f515260205fa000"
    packet = artifact(code)
    view = packet["formal"]["reading"]
    assert view == "evm.log0(pack_bytes<uint256>(128));\nstop"
    cost = "memory(3, 0, 32, 0)"
    assert price(packet, 3, cost) < price(packet, 4, cost)
    for pc in (3, 4):
        [value] = [m for m in sites(packet, pc) if m["role"] == "value"]
        assert value["precision"] == "conservative"
        assert view[value["readingStart"]:value["readingEnd"]] == "pack_bytes<uint256>(128)"
    assert verify(temp / "log-window.json", packet, source=code)["mapping"] == "replayed"
    bad = packet["formal"]["text"].replace(cost, "memory(3, 1, 32, 0)", 1)
    verify_text(temp / "log-window.evm", code, bad, 1)

    # Reading zero from pristine memory supplies the *address*, not
    # the surviving data word. The 33-byte view prevents forwarding.
    # The folded literal still has no address child.
    code = "60805f515260215fa000"
    packet = artifact(code)
    assert 'buffer = (bytes.zeros(31) ++ hex"80");' in packet["formal"]["reading"]
    assert len(sites(packet, 3)) == 1
    price(packet, 3, "memory(3, 0, 32, 0)")
    [writer] = sites(packet, 4)
    assert writer["role"] == "statement"
    assert 'hex"80"' in packet["formal"]["reading"][writer["readingStart"]:writer["readingEnd"]]
    assert verify(temp / "address.json", packet, source=code)["mapping"] == "replayed"

    # The paired stores use the same captured word twice. Sharing the
    # argument still leaves two field tokens in the declaration and
    # two independent memory prices in every caller. The first group
    # shares the longer nested overlay before the one-line pair.
    for first, second in (("5f", "6020"), ("6020", "5f")):
        body = first + "52" + second + "52"
        code = ("3480" + body + "60405fa0") * 20
        code += ("60043580" + body + first + "515060405fa0") * 22 + "00"
        packet = artifact(code)
        doc = packet["formal"]
        [pair] = [f for f in doc["certificate"]["functions"]
                  if "abi.packed_store" in doc["reading"][f["body"]["readingStart"]:f["body"]["readingEnd"]]]
        assert len(pair["calls"]) == 22
        fields = [m for m in packet["mapping"] if m["origins"][0]["kind"] == "byte-writer"
                  and pair["body"]["start"] <= m["start"] < pair["body"]["end"]]
        assert len(fields) == len(pair["calls"]) * 2
        by_step = {m["step"]: m for m in packet["mapping"] if m["role"] == "resource"}
        order = (0, 32) if first == "5f" else (32, 0)
        for i, (left, right) in enumerate(zip(fields[::2], fields[1::2], strict=True)):
            for name, start, end in (("reading", "readingStart", "readingEnd"), ("text", "start", "end")):
                assert doc[name][left[start]:right[end]] == f"x1, {order[1]}, x1"
            for field, offset in zip((left, right), order, strict=True):
                fee = by_step[field["step"]]
                assert doc["text"][fee["start"]:fee["end"]] == f"memory(3, {offset}, 32, 0)"
                call = pair["calls"][i]
                assert call["start"] <= fee["start"] < fee["end"] <= call["end"]
        assert verify(temp / "fields.json", packet, source=code)["mapping"] == "replayed"

    # A padded copy ending exactly at 64 leaves the word intact.
    # Moving it by one byte makes the surviving input necessary.
    for at in (32, 33, 95, 96):
        code = entry + f"60205f60{at:02x}3760405160025500"
        packet = artifact(code)
        disjoint = at in (32, 96)
        view = packet["formal"]
        assert (view["reading"] == "evm.sstore(2, 96);\nstop") == disjoint
        copy = f"memory(3, {at}, 32, 3)"
        assert [p for p in payment_spans(view["text"]).values() if p.startswith("memory(")] == [word, copy, word]
        if disjoint:
            assert price(packet, 4, word) < price(packet, 10, copy) < price(packet, 13, word)
        else:
            assert "evm.calldata()" in view["reading"] and "abi.cursor(buffer)" in view["reading"]
        verify_text(temp / "copy-word.evm", code, view["text"])
    strict = "345f5f3e00"
    copied = artifact(strict)
    assert "overlay(" not in copied["formal"]["reading"]
    price(copied, 3, "reply_range(3, 0, 0, x0, 3)")
    verify_text(temp / "strict.evm", strict, copied["formal"]["text"])
    empty = artifact(entry + "5f34a000")
    assert "evm.emit0(" in empty["formal"]["reading"]
    assert "buffer = " not in empty["formal"]["reading"].removeprefix('mut buffer = hex"";')
    price(empty, 4, word)

    # Both words are unknown at entry. The reader should name their
    # producers even when a packed commit and both reloads disappear.
    source = "335f52346020525f5160015560205160025500"
    pair = artifact(source)
    text = pair["formal"]["text"]
    assert "buffer" not in text and "unpack_bytes" not in text
    assert "evm.sstore(1, x0)" in text and "evm.sstore(2, x1)" in text
    assert (price(pair, 2, "memory(3, 0, 32, 0)") < price(pair, 6, "memory(3, 32, 32, 0)")
            < price(pair, 8, "memory(3, 0, 32, 0)") < price(pair, 14, "memory(3, 32, 32, 0)"))
    verify_text(temp / "origins.evm", source, text)
    verify_text(temp / "origins.evm", source, text.replace("evm.sstore(2, x1)", "evm.sstore(2, x0)"), 1)

    # A computed address may remain necessary solely for the dynamic
    # charge. Neither projection should invent an initial byte image.
    for code, receipt, result in [
        ("34515f5500", "memory(3, x0, 32, 0)", "evm.sstore(0, 0)"),
        ("60205f35f3", "memory(0, x0, 32, 0)", "return bytes.zeros(32)"),
        ("60525f35f3", "memory(0, x0, 82, 0)", "return bytes.zeros(82)"),
        ("5f3534fd", "memory(0, x1, x0, 0)", "revert bytes.zeros(x0)"),
    ]:
        window = artifact(code)["formal"]
        assert "buffer" not in window["text"] and result in window["reading"]
        assert window["text"].count(receipt) == 1
        verify_text(temp / "empty-window.evm", code, window["text"])
        verify_text(temp / "empty-window.evm", code, window["text"].replace(receipt, "0"), 1)

    # The log observes the store. At the same lexical address the
    # following load can still refer directly to the original value.
    start = "5f356020018034905260205fa0"
    captured = artifact(start + "515f5500")
    assert "evm.emit0(buffer.view(0, 32))" in captured["formal"]["reading"]
    assert "evm.sstore(0, x2)" in captured["formal"]["reading"]
    price(captured, 13, "memory(3, x1, 32, 0)")
    [use] = [m for m in sites(captured, 13) if m["role"] == "value"]
    assert captured["formal"]["reading"][use["readingStart"]:use["readingEnd"]] == "x2"
    # A byte store at an unknown distance can overlap the sampled word.
    alias = artifact(start + "60015f53515f5500")
    assert "unpack_bytes<uint256>(slice_zero_padded(buffer, x1, 32))" in alias["formal"]["reading"]

    gas = artifact(entry + "5a5f55595f5500")
    doc = gas["formal"]
    assert "buffer" not in doc["text"]
    assert price(gas, 4, word)[1] < doc["text"].index("evm.gas()") < doc["text"].index("resource.paid_words()")

    # One event observes only zero padding. The next sees the sole
    # nonzero byte. Its initial image must still be materialized.
    zero = artifact(entry + "605f5fa000")
    assert "buffer = overlay" not in zero["formal"]["reading"]
    assert "bytes.zeros" not in zero["formal"]["reading"]
    price(zero, 4, word)
    # The group boundary cuts through the entry writer. Use the parsed
    # token positions, including all repeated PUSH0 and POP prices.
    for pairs in (62, 63, 128):
        code = "5f50" * pairs + entry + "5a5f5500"
        packet = artifact(code)
        text = packet["formal"]["text"]
        assert "buffer" not in text and "evm.gas()" in text
        prices = payment_spans(text)
        assert list(prices.values()) == ["2"] * (2 * pairs) + ["3", "3", word, "2"]
        sites_by_step = {s["step"]: s for s in packet["mapping"] if s["role"] == "resource"}
        for i, span in enumerate(list(prices)[:2 * pairs + 3]):
            assert (sites_by_step[i]["start"], sites_by_step[i]["end"]) == span
        verify_text(temp / "grouped.evm", code, text)
    live = artifact(entry + "6001605fa000")
    [store] = sites(live, 4)
    assert store["role"] == "statement"
    assert live["formal"]["reading"][store["readingStart"]:store["readingEnd"]] == (
        'buffer = (bytes.zeros(95) ++ hex"60")')

    # Same initial write with a priced read in the same packed group.
    image = artifact("608060405260405150345060206040f3")
    assert price(image, 4, word) < price(image, 7, word)
    [value] = [m for m in sites(image, 4) if m["role"] == "value"]
    assert value["origins"][0]["kind"] == "byte-writer"
    assert image["formal"]["reading"][value["readingStart"]:value["readingEnd"]] == (
        '(bytes.zeros(95) ++ hex"80")')

    # Two scratch words disappear but each writer still has a different
    # native location. An intervening exponent keeps its local operand.
    packed = artifact("345f5260036020525f515000")
    assert "buffer" not in packed["formal"]["text"]
    first = "memory(3, 0, 32, 0)"
    assert price(packed, 2, first) < price(packed, 7, "memory(3, 32, 32, 0)") < price(packed, 9, first)
    dynamic = artifact("348060020a5f53602060405e00")
    assert "buffer" not in dynamic["formal"]["text"]
    assert (price(dynamic, 4, "exponent(10, x0)") < price(dynamic, 6, "memory(3, 0, 1, 0)")
            < price(dynamic, 11, "ranges(3, 64, 32, x0, 3)"))

    # A one-byte shift of the output window changes the alias decision.
    # A zero output length never discards the call's observable input.
    for op, value in [("f1", "5f"), ("f2", "5f"), ("f4", ""), ("fa", "")]:
        for end, start, folded, visible in [
            ("60206020", "60206020", True, False),
            ("60206021", "60206020", False, True),
            ("5f5f", "60206040", True, True),
        ]:
            message = entry + end + start + value + "60045a" + op + "5060405160025500"
            doc = artifact(message)["formal"]
            assert doc["reading"].count("evm.gas()") == 1
            assert ("evm.sstore(2, 96)" in doc["reading"]) == folded
            assert ('bytes.zeros(95) ++ hex"60"' in doc["reading"]) == visible

    for opcode, verb in [("f3", "return"), ("fd", "revert")]:
        source = "60806040525f3560e01c6312345678146016575f80fd5b6004356007025f526040515060205f" + opcode
        out = artifact(source)
        assert price(out, 4, word) < price(out, 30, first) < price(out, 33, word)
        [writer] = [m for m in sites(out, 30) if m["role"] == "value"]
        payload = "pack_bytes<uint256>((7 * abi.head(0)))"
        text = out["formal"]["reading"]
        assert text[writer["readingStart"]:writer["readingEnd"]] == payload
        assert f"{verb} {payload}" in text
        assert verify(temp / "direct.json", out, source=source)["mapping"] == "replayed"


def check_account_tests(temp):
    # The two operands carry different price lists. Check their positions
    # against actual physical rows on both sides of the native read.
    source = "60013b158015600c575f80fd5b505a5f5500"
    data = artifact(source)
    doc = data["formal"]
    rows = doc["certificate"]["rows"]
    assert "functions" not in doc["certificate"]
    assert doc["reading"].startswith('if (evm.extcodesize(1) == 0) { revert hex"" };')
    assert doc["text"].count("evm.extcodesize(") == 1
    assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
    sites = {rows[m["step"]]["pc"]: m for m in data["mapping"]}
    size, price, gas = (sites[pc] for pc in (2, 3, 14))
    assert sites[0]["end"] < size["start"] < size["end"] < price["start"] < gas["start"]
    assert doc["text"][size["start"]:size["end"]] == "evm.extcodesize(1)"
    assert doc["reading"][size["readingStart"]:size["readingEnd"]] == "evm.extcodesize(1)"
    for pc in (0, 3, 4, 5, 6):
        site = sites[pc]
        assert site["role"] == "resource" and doc["text"][site["start"]:site["end"]] == "3"
    assert doc["text"][gas["start"]:gas["end"]] == "evm.gas()"
    verify_text(temp / "account.evm", source, doc["text"])
    at = price["start"]
    verify_text(temp / "account.evm", source, doc["text"][:at] + "4" + doc["text"][at+1:], 1)
    unpriced = artifact("5f353b158015600c575f80fd5b5000")
    free = unpriced["formal"]
    assert "if (evm.extcodesize(evm.calldataload(0)) == 0)" in free["reading"]
    rows = free["certificate"]["rows"]
    for pc, expected in [(1, "evm.calldataload(0)"), (2, "evm.extcodesize(evm.calldataload(0))"),
                         (8, "(evm.extcodesize(evm.calldataload(0)) == 0)")]:
        [link] = [m for m in unpriced["mapping"] if rows[m["step"]]["pc"] == pc]
        assert free["reading"][link["readingStart"]:link["readingEnd"]] == expected
        assert ("evm.calldataload" if pc == 1 else "evm.extcodesize") in free["text"][link["start"]:link["end"]]
    # This path stores the actual size after the guard passes.
    live = artifact("60013b80600b575f80fd005b5f5500")["formal"]
    assert "let x0 = evm.extcodesize(1);" in live["reading"]
    assert "evm.sstore(0, x0)" in live["reading"]


def check_shifted_records(temp):
    # A base can occupy the entire word between SHL and ADD. Check
    # instruction starts, both transfer outcomes and the delivered text.
    for conditional in (False, True):
        code = bytearray(248)
        base = "7f" + "ff" * 31 + "e5" if conditional else "6005"
        lead = ("602035" if conditional else "") + "5f3560051b" + base + "01"
        prefix = bytes.fromhex(lead + ("575f5ffd" if conditional else "56"))
        code[:len(prefix)] = prefix
        for i in range(49, 94):
            if i % 32 != 5:
                code[i] = 0x5b
        # The residue matches at 165, but the byte is inside a PUSH2.
        code[164:167] = bytes.fromhex("615bab")
        for pc, word in [(101, 7), (133, 42)]:
            code[pc:pc+9] = bytes.fromhex(f"5b60{word:02x}5f5260205ff3")
        code[197:201] = bytes.fromhex("5b5f5ffd")
        code[229:231] = bytes.fromhex("5b00")
        src = code.hex()
        data = artifact(src)
        doc = data["formal"]
        assert doc["status"] == "certified"
        rows = doc["certificate"]["rows"]
        assert {r["pc"] for r in rows if r["opcode"] == 0x5b} == {101, 133, 197, 229}
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        assert ("evm.bad_branch()" if conditional else "evm.bad_jump()") in doc["reading"]
        assert (" - 27" if conditional else "5 + ") in doc["reading"]
        verify_text(temp / "based.evm", src, doc["text"].replace(" << 5", " << 4", 1), 1)

    # Copy all bytes, including suffix data used by RETURN. The first
    # two bytes select the arm. The MLOAD is still charged for the full 32-byte range.
    for width, shift, missing in [(8, 3, 7), (33, 5, 0)]:
        prior = "7f" + "ab" * 32 + "600752"
        start = bytes.fromhex(prior + f"5f3560f81c60{shift:02x}1b61")
        copy = bytes.fromhex(f"0160{width:02x}9060073960075160f01c56")
        arm = bytes.fromhex(f"5b60{max(width, 32):02x}6007f3")
        first = len(start) + 2 + len(copy)
        base = first + 35 * len(arm)
        stride = 1 << shift
        records = b"".join(
            (first + (i % 35)*len(arm)).to_bytes(2, "big") + bytes([i]) * (stride - 2)
            for i in range(256))
        src = (start + base.to_bytes(2, "big") + copy + arm * 35 + records[:len(records)-missing]).hex()
        data = artifact(src)
        doc = data["formal"]
        assert doc["status"] == "certified"
        assert doc["reading"].count("return ") == 35
        assert ("evm.bad_jump()" in doc["reading"]) == bool(missing)
        rows, text = doc["certificate"]["rows"], doc["text"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        [load] = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x51]
        assert text[load["start"]:load["end"]] == "memory(3, 7, 32, 0)"
        fee = f"memory(3, 7, {width}, 3)"
        assert list(payment_spans(text).values()).count(fee) == 1
        assert f"slice_zero_padded(evm.code(), ({base} + (x1 << {shift})), {width})" in text
        assert "unpack_bytes<uint16>(slice_zero_padded(buffer, 7, 2))" in text
        verify_text(temp / "record.evm", src, text)
        verify_text(temp / "short-copy.evm", src, text.replace(fee, "memory(3, 7, 2, 3)"), 1)


def check_frame_returns(temp):
    # Lean proves each selected region. Check the actual CLI projections
    # and price links for the two alternatives using the same table budget.
    # The separate SSTORE entry always receives its arguments on its own path.
    adjacent = "34601957600e5f356017815290565b5163ffffffff16565b005b5f5f5b5500"
    # STATICCALL, round the reply size, then check the signed length.
    # Write a code pointer and read it after another allocation.
    cursor = ("608060405234606257602060805f5f335afa506040513d601f19601f82011682018060405250"
              "8101905f602082840312156037575f80fd5b50505060405180604001604052606081525f6020"
              "82015260405160018152505b5163ffffffff16565b005b5f5f5b5500")
    for source, jumps in ((adjacent, (13, 22)), (cursor, (95,))):
        for profile in ("evm64", "unrestricted"):
            data = artifact(source, profile)
            doc = data["formal"]
            assert doc["status"] == "certified"
            text, view = doc["text"], doc["reading"]
            flags = ["--reading-context", profile, source]
            assert cli("--formal", *flags) == text.encode()
            assert cli(*flags) == view.encode() + b"\n"
            rows = doc["certificate"]["rows"]
            assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
            fees = {rows[m["step"]]["pc"]: m for m in data["mapping"] if m["role"] == "resource"}
            raw = text.encode()
            for pc in jumps:
                fee, dest = fees[pc], fees[pc + 1]
                assert raw[fee["start"]:fee["end"]] == b"8"
                assert raw[dest["start"]:dest["end"]] == b"1"
                assert fee["step"] + 1 == dest["step"]
            if source == cursor:
                assert "evm.returndatasize()" in view and "evm.slt(" in view
                for pc in (72, 88):
                    m = fees[pc]
                    assert re.fullmatch(rb"memory\(3, x\d+, 32, 0\)", raw[m["start"]:m["end"]])
            path = temp / "frame-return.evm"
            verify_text(path, source, text)
            verify_text(path, source, (raw[:fee["start"]] + b"9" + raw[fee["end"]:]).decode(), 1)
    # Move the adjacent load by one byte, overlap the old word by one
    # byte, or use an unsigned comparison that no longer excludes wrap.
    for source in ("34601c5760115f35601a815260010190565b5163ffffffff16565b005b5f5f5b5500",
                   cursor.replace("80604001604052", "80601f01604052"),
                   cursor.replace("84031215", "84031015")):
        doc = artifact(source)["formal"]
        assert doc["status"] == "hir-only" and doc["reason"] == "unresolved jump destination"


def check_carry_targets(temp):
    # The first input gives the saved-word address, the next its neighbour.
    # Incrementing the overlapping cursor may carry from that neighbour.
    # PC 54 is not one of the two labels pushed at the stores.
    source = ("34603a575f355f60206020356035845290830152906040805180820190915260"
              "3881525f6020820152505b5f015163ffffffff16565b5b005bfe5b5f5f5b5500")
    for profile in ("evm64", "unrestricted"):
        data = artifact(source, profile)
        doc = data["formal"]
        assert doc["status"] == "certified"
        text, view = doc["text"], doc["reading"]
        assert all(f" == {pc})" in view for pc in (53, 54, 56))
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        jumps = [m for m in data["mapping"] if rows[m["step"]]["pc"] == 52]
        paid = [m for m in jumps if m["role"] == "resource"]
        assert len(paid) == len({m["start"] for m in paid}) == 3
        assert all(text[m["start"]:m["end"]] == "8" for m in paid)
        [fault] = [m for m in jumps if m["role"] == "statement"]
        assert view[fault["readingStart"]:fault["readingEnd"]] == "evm.bad_jump()"
        path = temp / "carry-targets.evm"
        verify_text(path, source, text)
        verify_text(path, source, text.replace(" == 54)", " == 53)", 1), 1)
    # The neighbouring store could now overwrite the saved word.
    overlap = source.replace("5f6020602035", "5f601f602035", 1)
    assert artifact(overlap)["formal"]["status"] == "hir-only"


def check_shifted_table(temp):
    # More than 32 physical destinations but only four at multiples
    # of 64. The fifth apparent 0x5b at 192 belongs to PUSH2 data.
    # Inspect the emitted targets, the failing arm and the price of
    # each outgoing edge, including the untaken conditional edge.
    for conditional in (False, True):
        code = bytearray(330)
        prefix = bytes.fromhex(("602035" if conditional else "") + "5f355f1a60061b" +
                               ("575f5ffd" if conditional else "56"))
        code[:len(prefix)] = prefix
        code[16:59] = b"\x5b" * 43
        for pc, block in [(64, "5b60075f5260205ff3"), (128, "5b5f5ffd"),
                          (191, "615bab"), (256, "5b00"), (320, "5b602a5f5260205ff3")]:
            value = bytes.fromhex(block)
            code[pc:pc + len(value)] = value
        src = code.hex()
        data = artifact(src)
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        branch = 10 if conditional else 7
        prices = [doc["text"][m["start"]:m["end"]] for m in data["mapping"]
                  if rows[m["step"]]["pc"] == branch and m["role"] == "resource"]
        assert prices == (["10"] * 5 if conditional else ["8"] * 4)
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        assert {r["pc"] for r in rows if r["opcode"] == 0x5b} == {64, 128, 256, 320}
        assert "loop" not in doc["reading"] and " << 6" in doc["reading"]
        assert ("evm.bad_branch()" if conditional else "evm.bad_jump()") in doc["reading"]
        assert verify(temp / "stride.json", data, source=src)["ok"]
        verify_text(temp / "stride.evm", src, doc["text"].replace(" << 6", " << 5", 1), 1)

    # The packed index is a full input byte, with more distinct targets
    # than the generic indirect search. Check the serialized dispatch,
    # a partial table, an invalid entry and the 32-byte load price.
    blocks = [bytes.fromhex(f"5b60{i:02x}5f5260205ff3") for i in range(44)]
    prefix = bytes.fromhex("5f3560f81c60011b61")
    suffix = bytes.fromhex("016002905f395f5160f01c56")
    first = len(prefix) + 2 + len(suffix)
    base = first + sum(map(len, blocks))
    code = prefix + base.to_bytes(2, "big") + suffix + b"".join(blocks)
    labels = [first + len(blocks[0]) * (i % len(blocks)) for i in range(256)]
    for targets, bad in [(labels, False), (labels[:-1], True), (labels[:-1] + [0], True)]:
        src = (code + b"".join(t.to_bytes(2, "big") for t in targets)).hex()
        data = artifact(src)
        doc = data["formal"]
        assert doc["status"] == "certified"
        assert doc["reading"].count("return ") == len(blocks)
        assert ("evm.bad_jump()" in doc["reading"]) == bad
        assert "unpack_bytes<uint16>(slice_zero_padded(buffer, 0, 2))" in doc["reading"]
        rows = doc["certificate"]["rows"]
        assert {s["step"] for s in data["mapping"]} == set(range(len(rows)))
        [load] = [s for s in data["mapping"] if rows[s["step"]]["opcode"] == 0x51]
        assert load["role"] == "resource"
        assert doc["text"][load["start"]:load["end"]] == "memory(3, 0, 32, 0)"
        verify_text(temp / "table.evm", src, doc["text"])
        verify_text(temp / "table.evm", src, doc["text"].replace(
            "memory(3, 0, 32, 0)", "memory(3, 0, 2, 0)", 1), 1)

    # A low-byte mask gives the same bound as the high-byte shift.
    # The table lookup is shared before branching on its result.
    image = b"".join(t.to_bytes(2, "big") for t in labels)
    src = (code + image).hex().replace("5f3560f81c", "5f3560ff16", 1)
    data = artifact(src)
    doc = data["formal"]
    assert doc["status"] == "certified" and doc["reading"].count("return ") == len(blocks)
    rows = doc["certificate"]["rows"]
    [load] = [s for s in data["mapping"] if rows[s["step"]]["opcode"] == 0x51]
    assert load["role"] == "resource" and doc["text"][load["start"]:load["end"]] == "memory(3, 0, 32, 0)"
    assert "255 & evm.calldataload(0)" in doc["reading"]
    verify_text(temp / "masked.evm", src, doc["text"])

    # Distinct labels with the same large successor should keep one
    # physical copy of the suffix and all its internal checkpoints.
    common = first + 5 * len(blocks)
    suffix_block = bytes.fromhex("5b" + "3450" * 1000 + "00")
    jump = bytes.fromhex(f"5b61{common:04x}56")
    table = b"".join((first + 5 * (i % len(blocks))).to_bytes(2, "big") for i in range(256))
    src = (prefix + (common + len(suffix_block)).to_bytes(2, "big") + suffix +
           jump * len(blocks) + suffix_block + table).hex()
    data = artifact(src)
    doc = data["formal"]
    assert doc["status"] == "certified"
    rows = doc["certificate"]["rows"]
    assert {s["step"] for s in data["mapping"]} == set(range(len(rows)))
    for opcode in (0x34, 0x50):
        assert sum(r["opcode"] == opcode for r in rows) == 1000
    verify_text(temp / "joined.evm", src, doc["text"])


def check_frame_continuations(temp):
    # These inputs have more legal jump destinations than the generic
    # sparse switch. Exercise both frame discovery and publication.
    labels = "5b00" * 33
    copies = "5f365f5f60045afa1550" * 17
    for code, feature in [
        ("60b65f52" + copies + "60b65f525b5f5156" + labels, "evm.staticcall_into("),
        ("60145f52365f602037595f5560145f525b5f5156" + labels, "resource.paid_words()"),
        ("60155f52365f602037365f205060155f525b5f5156" + labels, "evm.keccak256("),
        # An unrelated copied field in an unreachable block must not
        # displace the live word used for the return address.
        ("345f5560406020526080515150601a6020515f01525b60405156" + labels + "60a0516080525b00",
         "evm.sstore("),
    ]:
        data = artifact(code)
        doc = data["formal"]
        assert doc["status"] == "certified" and feature in doc["text"]
        rows = doc["certificate"]["rows"]
        assert {s["step"] for s in data["mapping"]} == set(range(len(rows)))
        if copies in code:
            for opcode in (0xfa, 0x15, 0x50):
                assert sum(r["opcode"] == opcode for r in rows) == 17
            assert doc["reading"].count(feature) == 17
        verify_text(temp / "frame.evm", code, doc["text"])


def check_shared_computations(temp):
    # A cast may be shared. Both EXTCODESIZE operations, their physical
    # PCs, the old mask price and the two live uses must survive.
    mask = "73" + "ff" * 20 + "16"
    account = "803b5f55600155"
    same = "3480" + mask + account + mask + account + "00"
    packet = artifact(same)
    doc = packet["formal"]
    assert doc["reading"].count("cast<address>(") == 1
    assert doc["reading"].count("evm.extcodesize(x1)") == 2
    rows = doc["certificate"]["rows"]
    hits = [m for m in packet["mapping"] if rows[m["step"]]["opcode"] == 0x3b]
    assert [(rows[m["step"]]["pc"], doc["reading"][m["readingStart"]:m["readingEnd"]])
            for m in hits] == [(25, "evm.extcodesize(x1)"), (54, "evm.extcodesize(x1)")]
    [fee] = [m for m in packet["mapping"] if m["role"] == "resource" and rows[m["step"]]["pc"] == 52]
    assert doc["text"][fee["start"]:fee["end"]] == "3"
    verify_text(temp / "addresses.evm", same, doc["text"])
    other = "34" + mask + account + "600435" + mask + account + "00"
    assert artifact(other)["formal"]["reading"].count("cast<address>(") == 2

    # A word-aligned size shared with a priced copy. Check both operand
    # orders and a separately evaluated source offset. The eliminated
    # multiply still owns a 5-gas checkpoint before the dynamic charge.
    start = "3480602002602001600255"
    for order in ("602002", "60209002"):
        for offset, copy in ((0, "5f5f3760205fa000"), (68, "3660443760206044a000")):
            src = start + order + copy
            packet = artifact(src)
            doc = packet["formal"]
            assert doc["reading"].count(" * ") == 1
            assert "evm.sstore(2, (32 + x1))" in doc["reading"]
            assert f"memory(3, {offset}, x1, 3)" in doc["text"]
            rows = doc["certificate"]["rows"]
            [charge] = [m for m in packet["mapping"]
                        if rows[m["step"]]["opcode"] == 2 and m["role"] == "resource"]
            text = doc["text"]
            lo, hi = charge["start"], charge["end"]
            assert text[lo:hi] == "5" and hi < text.index(f"memory(3, {offset}, x1, 3)")
            verify_text(temp / "product.evm", src, text)
            verify_text(temp / "underpaid-product.evm", src, text[:lo] + "4" + text[hi:], 1)
    different = artifact(start + "601f90025f5f3760205fa000")["formal"]
    assert different["reading"].count(" * ") == 2 and "* 31)" in different["reading"]


def check_reload_sites(temp):
    # The update in a block with reloads denotes the full storage
    # operation, including its value, even when both loads disappear.
    for opcode, name in [("55", "sstore"), ("5d", "tstore")]:
        data = artifact("5f515060016002" + opcode + "5f515000")
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        [write] = [m for m in data["mapping"] if rows[m["step"]]["pc"] == 7]
        assert write["role"] == "statement"
        for field, a, b in (("text", "start", "end"), ("reading", "readingStart", "readingEnd")):
            assert doc[field][write[a]:write[b]] == f"evm.{name}(2, 1)"

    # At the 32-byte boundary an additional word can coexist with the
    # known one. Inward shifts of one byte overlap on either side.
    def source(pos):
        return "346040523360" + f"{pos:02x}" + "5260405160015560805ff3"

    for pos in (32, 33, 95, 96):
        data = artifact(source(pos))
        doc = data["formal"]
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        links = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x51]
        assert len(links) == 1
        [read] = links
        if pos in (32, 96):
            assert read["role"] == "resource"
            assert doc["text"][read["start"]:read["end"]] == "memory(3, 64, 32, 0)"
            assert "abi.packed_store<uint256, uint256>" in doc["reading"]
            assert "evm.sstore(1, x0)" in doc["reading"] and "abi.cursor(" not in doc["reading"]
            verify_text(temp / "reload.evm", source(pos), doc["text"])
        else:
            assert read["role"] == "value"
            assert doc["reading"][read["readingStart"]:read["readingEnd"]] == "abi.cursor(buffer)"

    # 64 and 320 have the same low byte. The caller's writes end at
    # 128, so the read at 320 still returns the initial zero word.
    far = "34604052336060526101405160015560805ff3"
    doc = artifact(far)["formal"]
    assert "evm.sstore(1, 0)" in doc["reading"]
    assert "memory(3, 320, 32, 0)" in doc["text"]
    # A write at 289 touches exactly the first byte of the same read.
    alias = "3460405233610121526101405160015560805ff3"
    assert "slice_zero_padded(buffer, 320, 32)" in artifact(alias)["formal"]["reading"]
    # The returned word controls a jump over more than the indirect
    # dispatch limit. A one-byte alias must not authorize this label.
    suffix = "565b345f5260205ff3" + "5b00"*160
    jump = "600d60405233606052604051" + suffix
    doc = artifact(jump)["formal"]
    assert doc["status"] == "certified" and "return pack_bytes<uint256>(evm.callvalue())" in doc["reading"]
    verify_text(temp / "reload-jump.evm", jump, doc["text"])
    near = artifact("600d60405233605f52604051" + suffix)
    assert near["formal"]["status"] == "hir-only"

    # Ordered persistent and transient effects keep their own origins
    # between two scratch images. An intervening memory read blocks
    # elimination of the first pair of writes.
    for code, op, verb in [("54", "evm.sload", "value"), ("5c", "evm.tload", "value"),
                           ("55", "evm.sstore", "statement"), ("5d", "evm.tstore", "statement")]:
        storing = verb == "statement"
        first = "602435" + ("602a" if storing else "") + "60043560076020525f5260405f20"
        middle = code + ("6008" if storing else "")
        last = "6020525f5260405f20545f5260605ff3"
        src = first + middle + last
        data = artifact(src)
        doc = data["formal"]
        assert doc["reading"].count("slot.mapping(") == 2
        assert doc["reading"].count("abi.packed_store<") == 1
        rows = doc["certificate"]["rows"]
        links = [m for m in data["mapping"] if rows[m["step"]]["pc"] == len(first)//2]
        assert any(m["role"] == verb and doc["reading"].startswith(op + "(", m["readingStart"]) for m in links)
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        assert artifact(first + middle + "5f5150" + last)["formal"]["reading"].count("abi.packed_store<") == 2
        verify_text(temp / "effects.evm", src, doc["text"])


def check_reply_functions(temp):
    # Mix RETURN and REVERT, PUSH0 and PUSH1, and different call-site
    # prices. The identity precompile receives a nonempty input.
    code = bytearray.fromhex("345f525f5f60205f60045afa50")
    actions = {}
    for i in range(20):
        zero = "5f" if i % 2 else "6000"
        prefix = "5f50" if i % 4 < 2 else ""
        action = "fd" if i % 3 else "f3"
        arm = bytes.fromhex(prefix + "3d" + zero + "803e3d" + zero + action)
        end = len(code) + 9 + len(arm)
        code.extend([0x60, i, 0x36, 0x14, 0x15, 0x61])
        code.extend(end.to_bytes(2, "big") + b"\x57" + arm + b"\x5b")
        actions[end - 1] = ("revert" if action == "fd" else "return", 2 if i % 2 else 3)
    source = code.hex() + "00"
    assert source == (Path(__file__).parent / "Fixtures/shared-replies.hex").read_text().strip()
    data = artifact(source)
    formal = data["formal"]
    cert = formal["certificate"]
    assert len(cert["functions"]) == 2
    assert {m["step"] for m in data["mapping"]} == set(range(len(cert["rows"])))
    assert formal["text"].count("reply_range(") == 2
    observed = {}
    for f in cert["functions"]:
        body = f["body"]
        assert formal["reading"][body["readingStart"]:body["readingEnd"]] == "slice(x1, 0, x0)"
        costs = formal["text"][body["start"]:body["end"]]
        fee = re.fullmatch(r"@gas\(([23]), 3, reply_range\(3, 0, 0, x0, 3\), 2, \1, "
                           r"memory\(0, 0, x0, 0\)\) slice\(x1, 0, x0\)", costs)
        assert fee and len(f["calls"]) == 10
        for call in f["calls"]:
            text = formal["reading"][call["readingStart"]:call["readingEnd"]]
            assert text == f'f{f["id"]}(evm.returndatasize(), evm.returndata())'
            observed[call["readingStart"]] = (int(fee[1]), body)
    by_step = {m["step"]: m for m in data["mapping"]}
    for i, row in enumerate(cert["rows"]):
        if row["pc"] not in actions:
            continue
        action, price = actions.pop(row["pc"])
        node = by_step[i]
        start = node["readingStart"]
        assert formal["reading"].startswith(action + " f", start)
        actual, body = observed.pop(start + len(action) + 1)
        assert actual == price
        value, copy = by_step[i - 6], by_step[i - 3]
        assert formal["text"][value["start"]:value["end"]] == "evm.returndatasize()"
        assert body["start"] <= copy["start"] < copy["end"] <= body["end"]
        assert formal["text"][copy["start"]:copy["end"]] == "reply_range(3, 0, 0, x0, 3)"
    assert not actions and not observed
    verify_text(temp / "replies.evm", source, formal["text"])
    for before, after in [("reply_range(3, 0, 0,", "reply_range(3, 1, 0,"),
                          ("evm.returndata()", "evm.calldata()"), ("slice(x1, 0,", "slice(x1, 1,")]:
        verify_text(temp / "replies.evm", source, formal["text"].replace(before, after, 1), 1)


class LabeledRuntime:
    """Assemble the jumps of a synthetic native CLI input with PUSH2 labels."""

    def __init__(self):
        self.code = bytearray()
        self.labels = {}
        self.refs = []

    def emit(self, text):
        self.code.extend(bytes.fromhex(text))

    def label(self, name):
        assert name not in self.labels
        self.labels[name] = len(self.code)
        self.code.append(0x5B)

    def push(self, value, width=2):
        self.code.append(0x5F + width)
        self.code.extend(value.to_bytes(width, "big"))

    def target(self, name):
        self.refs.append((len(self.code) + 1, name))
        self.push(0)

    def jump(self, name):
        self.target(name)
        self.code.append(0x56)

    def finish(self):
        for start, name in self.refs:
            self.code[start:start + 2] = self.labels[name].to_bytes(2, "big")
        return self.code.hex()


def check_retained_length(temp):
    # The theorem about overlap covers the cell lookup. Here the CLI must
    # discover the length through a stack alias, remove the synthetic loop
    # and still map every instruction, including the final physical label.
    def program(reply, copied):
        r = LabeledRuntime()
        r.target("exit")
        r.emit("600052")  # Save the destination at offset zero.
        r.emit("6004608052")  # Four-byte payload at offset 160, length at 128.
        r.push(0x12345678 << 224, 32)
        r.emit("60a0526080600480")  # Retain the base below the CALL arguments.
        r.push(reply, 1)
        r.emit("600460a05f60045af1505051")
        if copied:
            r.emit("60c05260c05160e0525b60e051")  # Copy the count into a new entry.
        r.emit("6020015f90525b60005156")  # A write at length + 32, then a saved jump.
        r.emit("5b00" * 33)  # Too many valid destinations for the sparse fallback.
        r.label("exit")  # Implicit STOP after the last JUMPDEST.
        return r.finish()

    views = []
    for copied in (False, True):
        source = program(160, copied)
        packet = artifact(source)
        doc = packet["formal"]
        assert doc["status"] == "certified"
        views.append(doc["reading"])
        assert "loop" not in doc["reading"] and doc["reading"].endswith("stop")
        assert doc["reading"].count("evm.call_into(") == 1
        assert doc["text"].count("memory(3, 128, 32, 0)") == 2
        assert "memory(3, 36, 32, 0)" in doc["text"]
        assert ("memory(3, 224, 32, 0)" in doc["text"]) == copied
        rows = doc["certificate"]["rows"]
        assert {s["step"] for s in packet["mapping"]} == set(range(len(rows)))
        assert (rows[-1]["pc"], rows[-1]["opcode"]) == (len(source) // 2 - 1, 0x5B)
        assert sum(r["opcode"] == 0xF1 for r in rows) == 1
        verify_text(temp / "length.evm", source, doc["text"])

        # Moving the reply left by one byte can overwrite the length.
        alias = program(159, copied)
        verify_text(temp / "length.evm", alias, doc["text"], code=1)
        other = artifact(alias)["formal"]
        assert other["status"] == "hir-only" and other["reason"] == "unresolved jump destination"
    assert views[0] == views[1]


def check_closed_transfer(temp):
    # The address in the first store becomes the target of the second
    # JUMP. The first store grows memory to five words. The load and
    # both jumps retain their individual charges after forwarding.
    direct = "61000f60805261000a565b608051565b"
    taken = "6001608052608051600e575f5ffd5b"
    # A zero condition need not validate address 1 in the PUSH payload.
    skipped = "6000608052608051600157"
    for start, jumps in ((direct, [0x56, 0x56]), (taken, [0x57]), (skipped, [0x57])):
        code = start + "607060005260206000f3"
        data = artifact(code)
        doc = data["formal"]
        assert doc["status"] == "certified" and doc["certificate"]["kind"] == "structured"
        assert doc["reading"] == "return pack_bytes<uint256>(112)"
        assert doc["text"].count("memory(3, 128, 32, 0)") == 2
        rows = doc["certificate"]["rows"]
        assert [r["opcode"] for r in rows if r["opcode"] in (0x56, 0x57)] == jumps
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        assert all(row["opcode"] == int(code[row["pc"] * 2:row["pc"] * 2 + 2], 16)
                   for row in rows)
        verify_text(temp / "paid-transfer.evm", code, doc["text"])
        changed = doc["text"].replace("memory(3, 128, 32, 0)", "18", 1)
        verify_text(temp / "static-cost.evm", code, changed, code=1)

        for tail, result in (("00", "stop"), ("607060005260206000fd", "revert pack_bytes<uint256>(112)")):
            src = start + tail + "605b00" + "5b00" * 36
            packet = artifact(src)
            body = packet["formal"]
            assert body["reading"] == result
            assert body["text"].count("memory(3, 128, 32, 0)") == 2
            assert {m["step"] for m in packet["mapping"]} == set(range(len(body["certificate"]["rows"])))
            assert verify(temp / "closed-transfer.json", packet, source=src)["behavior"] == "certified"


def check_memory_labels(temp):
    # Give the scanner more physical destinations than the bounded
    # menu. Each admitted entry must still point to a real instruction.
    def finish(r):
        r.emit("5b00" * 36)
        return r.finish()

    def indexed(floating, gap=32, count=9, edit=""):
        r = LabeledRuntime()
        if floating:
            r.emit("600035")
        for i in range(9):
            r.target(i)
            if floating:
                r.emit("81")
                if i:
                    r.push(i * gap)
                    r.emit("01")
            else:
                r.push(128 + i * gap)
            r.emit("52")
        r.emit(edit)
        r.push(count, 1)
        r.emit("60203506")
        r.push(gap, 1)
        r.emit("02")
        if not floating:
            r.emit("6080")
        r.emit("015163ffffffff1656")
        for i in range(9):
            r.label(i)
            r.push(112 + i, 1)
            r.emit("60005260206000f3")
        return finish(r)

    def called(offset, size=32):
        r = LabeledRuntime()
        r.target("resume")
        r.emit("608052")
        r.push(size, 1)
        r.push(offset, 1)
        r.emit("600060006000600035610384f160805156")
        r.label("resume")
        r.emit("5000")
        return finish(r)

    def loop(edit=""):
        r = LabeledRuntime()
        r.emit("600035")
        r.target("alternate")
        r.emit("57")
        for shift in (0, 1):
            if shift:
                r.label("alternate")
            for i in range(4):
                r.target((i + shift) % 4)
                r.push(128 + 32 * i, 1)
                r.emit("52")
            r.jump("ready")
        r.label("ready")
        r.emit("6000")
        r.label("loop")
        r.emit("6004811015")
        r.target("done")
        r.emit("57" + edit + "608081602002015163ffffffff1656")
        for i in range(4):
            r.label(i)
            r.push(i + 1, 1)
            r.emit("600052600101")
            r.jump("loop")
        r.label("done")
        r.emit("60206000f3")
        return finish(r)

    def exported(source):
        data = artifact(source)
        doc = data["formal"]
        assert doc["status"] == "certified" and "bad_jump" not in doc["reading"]
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        assert any(row["opcode"] == 0x51 for row in rows)
        assert all(row["opcode"] == int(source[row["pc"] * 2:row["pc"] * 2 + 2], 16)
                   for row in rows)
        verify_text(temp / "memory-jump.evm", source, doc["text"])
        return doc

    for src in (indexed(False), indexed(True), indexed(False, edit="6000606052")):
        doc = exported(src)
        assert doc["reading"].count("unpack_bytes<uint256>") == 1
        assert re.search(r"memory\(3, x\d+, 32, 0\)", doc["text"])
        for i in range(9):
            assert f"return pack_bytes<uint256>({112 + i})" in doc["reading"]

    # The two preceding blocks install different permutations. A
    # separate region must keep each route's actual memory requirements.
    for src in (loop(), loop("6000606052")):
        doc = exported(src)
        assert "loop {" in doc["reading"] and doc["certificate"]["regions"]
    for src in (called(160), called(96), called(128, 0)):
        doc = exported(src)
        assert doc["reading"].count("evm.call_into(") == 1
        assert "memory(3, 128, 32, 0)" in doc["text"]

    # A tenth index, overlapping cells, an unknown address, an alias in
    # the loop and even a one-byte call overlap invalidate the shortcut.
    for src in (indexed(False, count=10), indexed(True, gap=31),
                indexed(False, edit="600060203552"), loop("6000609f53"),
                called(159), called(97)):
        doc = artifact(src)["formal"]
        assert doc["status"] == "hir-only" and doc["reason"] == "unresolved jump destination"


def check_shared_returns(temp):
    # Eight nested two-way calls make 256 combinations of saved return
    # addresses. Check physical origins, the published register interfaces
    # and every transferred tag in both native projections.
    r = LabeledRuntime()
    code = r.code
    label, push, send, jump = r.label, r.push, r.target, r.jump
    send("done")
    jump(0)
    label("done")
    code.extend(bytes.fromhex("60205ff3"))
    for level in range(8):
        label(level)
        push(level * 32)
        code.append(0x35)
        send(("other", level))
        code.append(0x57)
        for branch in (0, 1):
            if branch:
                label(("other", level))
            send((level, branch))
            jump(level + 1)
            label((level, branch))
            code.append(0x56)
    label(8)
    push(8 * 32)
    code.append(0x35)
    send("fail")
    code.extend([0x57, 0x5F])
    for word in range(9, 31):
        push(32 * word)
        code.extend([0x35, 0x18])
    code.extend([0x5F, 0x52, 0x56])
    label("fail")
    code.extend([0x5F, 0x5F, 0xFD])
    source = r.finish()
    result = artifact(source)
    program = result["formal"]
    assert program["status"] == "certified"
    certificate = program["certificate"]
    rows = certificate["rows"]
    assert {m["step"] for m in result["mapping"]} == set(range(len(rows)))
    regions = certificate["regions"]
    assert sorted(r["tag"] for r in regions) == list(range(len(regions)))
    assert any(r.get("preserved", 0) >= 2 and len(r["jumps"]) > 1 for r in regions)
    seen = set()
    for region in regions:
        row = rows[region["step"]]
        assert row["pc"] == region["pc"] and row["opcode"] == code[row["pc"]] == 0x5B
        for jump in region["jumps"]:
            pair = (jump["start"], jump["readingStart"])
            assert pair not in seen
            seen.add(pair)
            text = program["text"][jump["start"]:jump["end"]]
            reading = program["reading"][jump["readingStart"]:jump["readingEnd"]]
            tag = str(region["tag"])
            assert text == reading and (text == tag or text.startswith("(" + tag + ", "))
    verify_text(temp / "returns.evm", source, program["text"])
    assert "@gas(8)" in program["text"]
    verify_text(temp / "wrong-return-price.evm", source,
                program["text"].replace("@gas(8)", "@gas(7)", 1), code=1)


def check_repeated_pair(temp):
    # Each comparison swaps the same two calldata words. A failing
    # check in between must precede the second, conditional schedule.
    start = "5f3560203581818181106100135790610014565b5b8061001d575f80fd5b91909290"
    end = "60005260205260405260605260805ff3"
    source = start + "81811061002e579061002f565b5b" + end
    target = temp / "pair.json"
    for profile in ("evm64", "unrestricted"):
        data = artifact(source, profile)
        doc = data["formal"]
        text = doc["text"]
        assert doc["reading"].count("if (x1 < x0)") == 1
        assert doc["reading"].count("pack_bytes<uint256>(x2)") == 2
        assert doc["reading"].count("pack_bytes<uint256>(x3)") == 2
        assert "branch(" not in doc["reading"]
        assert text.index("revert") < text.index("branch(") < text.index("return ")
        rows = doc["certificate"]["rows"]
        fees, tests = [], []
        for loc in sorted(data["mapping"], key=lambda m: m["step"]):
            row = rows[loc["step"]]
            key = row["pc"]
            token = text[loc["start"]:loc["end"]]
            if loc["role"] == "resource" and (key == 40 or token.startswith("branch(")):
                assert loc["origins"][0]["pc"] == key
                fees.append((key, token))
            if key in (13, 40) and loc["role"] == "statement":
                tests.append((key, token, doc["reading"][loc["readingStart"]:loc["readingEnd"]]))
        assert tests == [(pc, "(x1 < x0)", "(x1 < x0)") for pc in (13, 40)]
        assert fees == [(40, "10"), (46, "branch(x4, 1, 0)"), (41, "branch(x4, 0, 3)"),
                        (42, "branch(x4, 0, 3)"), (45, "branch(x4, 0, 8)")]
        assert verify(target, data, source=source)["behavior"] == "certified"
        doc["text"] = text.replace("branch(x4, 1, 0)", "branch(x4, 0, 1)")
        verify(target, data, code=1, source=source)
        verify_text(temp / "pair.evm", source, doc["text"], 1)

    # Reverse the predicate, reverse the output order, or change a
    # source word. Similar operand lists do not authorize reuse.
    for later in ("81811161002e579061002f565b5b", "81811061002d5761002f565b905b",
                  "506040358181106100325790610033565b5b"):
        doc = artifact(start + later + end)["formal"]
        assert doc["status"] == "certified" and "branch(" not in doc["text"]

    # A short third comparison uses a different operand. It cannot
    # share the first binding and has no reason to return a dummy bit.
    third = ("333481818181106100105790610011565b5b919092908181106100225790610023565b5b"
             "32348181106100325790610033565b5b60005260205260405260605260805260a05260c05ff3")
    for profile in ("evm64", "unrestricted"):
        data = artifact(third, profile)
        doc = data["formal"]
        assert doc["reading"].count("if (") == 2
        assert "let (x2..x4) =" in doc["reading"] and "let (x8, x9) =" in doc["reading"]
        assert doc["text"].count("branch(x4,") == 4
        assert doc["text"].count(", true)") == doc["text"].count(", false)") == 1
        assert not doc["certificate"].get("functions")
        assert verify(target, data, source=third)["behavior"] == "certified"


def check_reused_words(temp):
    # Two instructions can end at distinct occurrences of the same
    # printed name. SUB supplies the right input. The repeated CALLER
    # supplies the left one, after its own fee.
    source = "3360040160205f5f376004900333015f5500"
    doc = artifact(source)
    f = doc["formal"]
    assert f["reading"].count("evm.caller()") == 1
    assert "evm.sstore(0, (x0 + x0))" in f["reading"]
    rows = f["certificate"]["rows"]
    sites = {(rows[m["step"]]["pc"], m["role"]): m for m in doc["mapping"]}
    prices = [sites[pc, "resource"] for pc in (3, 8, 12, 13)]
    assert all(a["end"] < b["start"] for a, b in zip(prices, prices[1:]))
    assert [f["text"][p["start"]:p["end"]] for p in prices] == ["3", "memory(3, 0, 32, 3)", "3", "2"]
    left, right = sites[13, "value"], sites[12, "value"]
    for view, lo, hi in (("text", "start", "end"), ("reading", "readingStart", "readingEnd")):
        assert f[view][left[lo]:left[hi]] == f[view][right[lo]:right[hi]] == "x0"
        assert f[view][left[lo]:right[hi]] == "x0 + x0"
    assert verify(temp / "recalled.json", doc, source=source)["ok"]

    # Reuse across a write should preserve the original native
    # value, including at word wrap. Distinguish subtraction order and
    # a displacement missing the reference point by just one byte.
    base = "3660049003805f55"
    end = "60015500"
    for amount in ("600401", "60049001", "600201600201"):
        assert "evm.sstore(1, x0)" in artifact(base + amount + end)["formal"]["reading"]
    for code, span in (("36600403805f55600401", "(4 + x1)"),
                       (base + "600501", "(5 + x1)"),
                       ("36600401805f55600403", "(4 - x1)"),
                       ("3460049003805f5536600401", "(4 + evm.calldatasize())")):
        assert f"evm.sstore(1, {span})" in artifact(code + end)["formal"]["reading"]
    full = "347f" + "ff" * 32 + "01805f55"
    assert "evm.sstore(1, x0)" in artifact(full + "600101" + end)["formal"]["reading"]
    assert "evm.sstore(1, (2 + x1))" in artifact(full + "600201" + end)["formal"]["reading"]

    # Either polarity of a repeated check can precede a bare cached
    # getter or have a rewritten operand in the discarded arm.
    for op in ("818114", "81811415"):
        for prefix, success, failure in (("33", "335f5500", "825f5260205ffd"),
                                         ("33600401", "015f5500", "82600490035f5260205ffd")):
            r = LabeledRuntime()
            r.emit(prefix + "5f35602035")
            for arm in ("first", "second"):
                r.emit(op)
                r.target(arm)
                r.emit("57")
            r.emit(success)
            r.label("first")
            r.emit("5f80fd")
            r.label("second")
            r.emit(failure)
            code = r.finish()
            packet = artifact(code)
            formal = packet["formal"]
            assert formal["reading"].count("revert") == 1
            rows = formal["certificate"]["rows"]
            first, second = (i for i, row in enumerate(rows) if row["opcode"] == 0x57)
            by_step = {(m["step"], m["role"]): m for m in packet["mapping"]}
            assert (first, "statement") in by_step
            fee = by_step[second, "resource"]
            assert formal["text"][fee["start"]:fee["end"]] == "10"
            if prefix == "33":
                assert rows[second + 1]["opcode"] == 0x33
                getter = by_step[second + 1, "resource"]
                assert fee["end"] < getter["start"]
                assert formal["text"][getter["start"]:getter["end"]] == "2"
            verify_text(temp / "guard-reuse.evm", code, formal["text"])


def check_paid_guards(temp):
    # The first test masks a numeric call flag. Keep the conversion
    # inline in that condition, without inhibiting later short guards.
    code = bytearray.fromhex("345f52365f5f60205f60045afa161561")
    failed = bytes.fromhex("5f503d5f803e3d5ffd")
    code.extend((len(code) + 3 + len(failed)).to_bytes(2, "big") + b"\x57" + failed + b"\x5b")
    # Even guards fall through to the revert. Odd guards jump to it,
    # paying for an extra JUMPDEST only in that arm. Both use the same
    # reply helper. Its invocation and its prefix prices are per occurrence.
    targets = []
    for i in range(20):
        code.extend([0x60, i, 0x36, 0x14])
        if i % 2 == 0:
            code.append(0x15)
        code.extend([0x61, 0, 0, 0x57])
        if i % 2:
            targets.append(len(code) - 3)
        else:
            code[-3:-1] = (len(code) + len(failed)).to_bytes(2, "big")
            code.extend(failed + b"\x5b")
    code.append(0)
    for pos in targets:
        code[pos:pos + 2] = len(code).to_bytes(2, "big")
        code.extend(b"\x5b" + failed)

    source = code.hex()
    data = artifact(source)
    formal = data["formal"]
    rows = formal["certificate"]["rows"]
    [helper] = formal["certificate"]["functions"]
    by_step = {m["step"]: m for m in data["mapping"]}
    assert set(by_step) == set(range(len(rows)))
    mask, *tests = [by_step[i] for i, r in enumerate(rows) if r["opcode"] == 0x57]
    failure, *exits = [by_step[i] for i, r in enumerate(rows) if r["opcode"] == 0xfd]
    first_call, *calls = helper["calls"]
    assert len(tests) == len(exits) == len(calls) == 20
    assert formal["text"].count("evm.calldatasize()") == formal["reading"].count("evm.calldatasize()") == 21
    flag = re.search(r"@inline (x\d+) = bool\.word\((x\d+)\);", formal["text"])
    assert flag and mask["role"] == failure["role"] == "statement"
    for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
        word = f"@use({flag[1]})" if view == "text" else f"bool.word({flag[2]})"
        assert formal[view][mask[lo]-3:mask[lo]] == "if "
        assert re.fullmatch(rf"\(\({re.escape(word)} & x\d+\) != 0\)", formal[view][mask[lo]:mask[hi]])
        assert first_call[lo] == failure[lo] + 7 and first_call[hi] == failure[hi]
    prices = dict(groups(formal["text"]))

    def check_prices(start, steps, visible):
        # Match by ordinal within this attribute, even for equal charges.
        for step, (span, price) in zip(steps, prices[start].items(), strict=True):
            assert price == str(rows[step]["gas"])
            if rows[step]["opcode"] == 0x57:
                continue  # JUMPI itself links to the evaluated condition.
            fee = by_step[step]
            assert fee["role"] == "resource" and (fee["start"], fee["end"]) == span
            assert (fee["readingStart"], fee["readingEnd"]) == visible

    name = f'f{helper["id"]}('
    for i, (test, exit_site, call) in enumerate(zip(tests, exits, calls)):
        comparison, op = ("==", " && ") if i % 2 else ("!=", " || ")
        assert test["role"] == exit_site["role"] == "statement"
        prefix = "@gas(1, 2, 2) " if i % 2 else "@gas(2, 2) "
        for view, lo, hi in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            text = formal[view]
            if i == 0:
                # This occurrence consumes the native read in place.
                a = "@gas(1, 3) " if view == "text" else ""
                b = "@gas(3, 3, 3, 10) " if view == "text" else ""
                assert text[test[lo]:test[hi]] == f"({a}evm.calldatasize() != {b}0)"
            else:
                assert re.fullmatch(rf"\(x\d+ {comparison} {i}\)", text[test[lo]:test[hi]])
            assert text[test[hi]:exit_site[lo]] == op
            assert text[exit_site[lo]:call[lo]] == "revert " and exit_site[hi] == call[hi]
            size = (prefix if view == "text" else "") + "evm.returndatasize()"
            assert text[call[lo]:call[hi]] == f"{name}{size}, evm.returndata())"
        j = test["step"]
        first = j - (2 if i % 2 else 3)
        # EQ and optional ISZERO contribute to this condition. The target PUSH only pays.
        assert [o["pc"] for o in test["origins"]] == [rows[j]["pc"]] + [r["pc"] for r in rows[first:j-1]]
        if i == 0:
            size = by_step[first - 1]
            assert rows[first - 1]["opcode"] == 0x36 and size["role"] == "value"
            assert formal["text"][size["start"]:size["end"]] == "evm.calldatasize()"
            check_prices(test["start"] + 1, range(first - 3, first - 1),
                         (size["readingStart"], size["readingEnd"]))
            # EQ, ISZERO and the destination are attached to the literal.
            check_prices(size["end"] + len(" != "), range(first, j + 1),
                         (test["readingEnd"] - 2, test["readingEnd"] - 1))
        else:
            head = "@gas(3, 3, 10) (" if i % 2 else "@gas(3, 3, 3, 10) ("
            start = test["start"] - len(head)
            assert formal["text"][start:test["start"]] == head
            check_prices(start, range(first, j + 1), (test["readingStart"] - 1, exit_site["readingEnd"] + 1))
        arg = call["readingStart"] + len(name)
        check_prices(call["start"] + len(name), range(j + 1, j + (4 if i % 2 else 3)),
                     (arg, arg + len("evm.returndatasize()")))
    verify_text(temp / "paid-guards.evm", source, formal["text"])
    for old, new in [(" || ", " && "), (" && ", " || "), ("@gas(1, 2, 2)", "@gas(2, 2)")]:
        verify_text(temp / "paid-guards.evm", source, formal["text"].replace(old, new, 1), code=1)


def check_interval_positions(temp):
    # One byte bounds the argument. Test the emitted mask checkpoint
    # and a subtraction spanning zero, where the mask must remain.
    def sample(op):
        return "5f3560ff16" + op + "61ffff165f5260205ff3"

    for op, kept in [("61010001", False), ("601102", False), ("60081b", False),
                     ("61040003", False), ("60809003", True), ("60fb1b", True)]:
        data = artifact(sample(op))
        doc = data["formal"]
        assert ("65535 &" in doc["reading"]) == kept
        rows = doc["certificate"]["rows"]
        [_, second] = [i for i, row in enumerate(rows) if row["opcode"] == 0x16]
        fees = [m for m in data["mapping"] if m["step"] == second and m["role"] == "resource"]
        assert len(fees) == 1 and doc["text"][fees[0]["start"]:fees[0]["end"]] == "3"
    # Unreachable code disappears. The charge at the proven comparison
    # and its JUMPI are both still in the serialized program.
    source = "5f3560ff1661010001156010575f5ffd5b00"
    data = artifact(source)
    doc = data["formal"]
    assert "revert" in doc["reading"] and "stop" not in doc["reading"]
    resources = {doc["certificate"]["rows"][m["step"]]["opcode"]:
                 doc["text"][m["start"]:m["end"]] for m in data["mapping"] if m["role"] == "resource"}
    assert resources[0x15] == "3" and resources[0x57] == "10"
    verify_text(temp / "interval.evm", source, doc["text"])


def check_repeated_casts(temp):
    # The word law holds in Lean. Check the two paid AND locations in
    # both delivered projections after a store separates the two masks.
    for prefix, width, field, arg in [
        ("5f35", 160, "address", "evm.calldataload(0)"),
        ("33", 128, "uint128", "evm.caller()"),
    ]:
        first = prefix + f"6001600160{width:02x}1b03"
        second = first + "165f5f52" + f"{95 + width // 8:02x}" + "ff" * (width // 8)
        source = second + "1660005260206000f3"
        for profile in ("evm64", "unrestricted"):
            data = artifact(source, profile)
            doc = data["formal"]
            read, text = doc["reading"], doc["text"]
            cast = f"cast<{field}>"
            assert read == f"return pack_bytes<uint256>({cast}({arg}))"
            rows = doc["certificate"]["rows"]
            steps = [i for i, r in enumerate(rows) if r["opcode"] == 0x16]
            assert [rows[i]["pc"] for i in steps] == [len(first) // 2, len(second) // 2]
            fees = []
            for step in steps:
                sites = [m for m in data["mapping"] if m["step"] == step]
                [value] = [m for m in sites if m["role"] == "value"]
                [price] = [m for m in sites if m["role"] == "resource"]
                assert read[value["readingStart"]:value["readingEnd"]] == f"{cast}({arg})"
                assert text[value["start"]:value["end"]] == f"{cast}(@use(x0))"
                fees.append((price["start"], price["end"]))
            assert fees[0][1] < fees[1][0]
            assert [payment_spans(text)[k] for k in fees] == ["3", "3"]
            path = temp / "narrow.evm"
            verify_text(path, source, text)
            start, end = fees[1]
            verify_text(path, source, text[:start] + "2" + text[end:], code=1)


def check_short_constants(temp):
    # Confirm native spelling, exact arithmetic locations and paid steps.
    # Zero and wraparound are covered by the word identities in Lean.
    minus32 = "7f" + "ff" * 31 + "e0"
    low112 = "6d" + "ff" * 14
    end = "5f5260205ff3"

    def scalar_at(data, pc):
        # One value at the actual use. A moved definition also has a
        # separate price in the original instruction order.
        formal = data["formal"]
        rows = formal["certificate"]["rows"]
        sites = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]
        [value] = [m for m in sites if m["role"] == "value"]
        assert [m["role"] for m in sites] in (["value"], ["resource", "value"])
        if len(sites) == 2:
            price = sites[0]
            assert price["step"] == value["step"]
            assert payment_spans(formal["text"])[price["start"], price["end"]] == "3"
        return value
    for prefix, opcode, expression in [
        ("34" + minus32, "01", "(evm.callvalue() - 32)"),
        (minus32 + "34", "01", "(evm.callvalue() - 32)"),
        (minus32 + "34", "03", "(evm.callvalue() + 32)"),
        ("34" + minus32, "16", "(evm.not(31) & evm.callvalue())"),
        ("34" + minus32, "17", "(evm.not(31) | evm.callvalue())"),
        ("34" + minus32, "18", "(evm.not(31) ^ evm.callvalue())"),
        ("34" + low112, "16", "cast<uint112>(evm.callvalue())"),
        (low112 + "34", "16", "cast<uint112>(evm.callvalue())"),
    ]:
        source = prefix + opcode + end
        data = artifact(source)
        formal = data["formal"]
        assert formal["reading"] == f"return pack_bytes<uint256>({expression})"
        rows = formal["certificate"]["rows"]
        link = scalar_at(data, len(prefix) // 2)
        assert link["role"] == "value" and rows[link["step"]]["opcode"] == int(opcode, 16)
        assert formal["reading"][link["readingStart"]:link["readingEnd"]] == expression
        assert list(payment_spans(formal["text"]).values()) == ["3", "3", "2", "memory(3, 0, 32, 0)", "3", "2"]
        assert verify(temp / "word.json", data, source=source)["ok"]
        verify_text(temp / "word.evm", source, formal["text"])
    # A PUSH32 can carry a left-aligned byte, selector or address.
    # The source contains no SHL. Only the word expression changes.
    for value, shift, compact in [
        ("ff", 248, "255"),
        ("a9059cbb", 224, "0xa9059cbb"),
        ("d0e30db0", 224, "0xd0e30db0"),
        ("5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f", 96, "0x5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f"),
    ]:
        word = value.ljust(64, "0")
        source = "347f" + word + "17" + end
        data = artifact(source)
        formal = data["formal"]
        rows = formal["certificate"]["rows"]
        assert [r["opcode"] for r in rows] == [0x34, 0x7f, 0x17, 0x5f, 0x52, 0x60, 0x5f, 0xf3]
        site = scalar_at(data, rows[2]["pc"])
        expr = f"({compact} << {shift})"
        for view, first, past in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            assert expr in formal[view][site[first]:site[past]]
        assert list(payment_spans(formal["text"]).values()) == ["3", "3", "2", "memory(3, 0, 32, 0)", "3", "2"]
        assert verify(temp / "aligned.json", data, source=source)["ok"]
        verify_text(temp / "aligned.evm", source, formal["text"].replace(expr, f"({compact} << {shift-1})"), 1)
        dirty = word[:-1] + "1"
        assert ("0x" + dirty) in cli("347f" + dirty + "17" + end).decode()
    # Materialized comparisons and modular arithmetic have a different
    # consumer order. Check the native expression at the actual opcode.
    padded = "7f23b872dd" + "00" * 28
    for before, opcode, expected in [
        ("34", "14", "bool.word(((0x23b872dd << 224) == evm.callvalue()))"),
        ("34", "03", "((0x23b872dd << 224) - evm.callvalue())"),
        ("34", "12", "evm.slt((0x23b872dd << 224), evm.callvalue())"),
        ("34604090", "08", "evm.addmod((0x23b872dd << 224), evm.callvalue(), 64)"),
        ("34604090", "09", "evm.mulmod((0x23b872dd << 224), evm.callvalue(), 64)"),
    ]:
        data = artifact(before + padded + opcode + end)
        formal = data["formal"]
        rows = formal["certificate"]["rows"]
        assert not any(row["opcode"] == 0x1b for row in rows)
        [link] = [m for m in data["mapping"] if m["role"] == "value" and
                  rows[m["step"]]["pc"] == len(before)//2 + 33]
        assert formal["reading"][link["readingStart"]:link["readingEnd"]] == expected

    source = "345f527fa9059cbb" + "00" * 28 + "60205260405ff3"
    data = artifact(source)
    assert "pack_bytes<uint256>((0xa9059cbb << 224))" in data["formal"]["reading"]
    assert verify(temp / "aligned-write.json", data, source=source)["ok"]

    # 0xfffffffc is not a negative EVM offset. Reversing SUB changes the
    # value. A hole in the mask must not become a contiguous bit field.
    assert "0xfffffffc" in cli("63fffffffc3401" + end).decode()
    assert "+ 32" not in cli("34" + minus32 + "03" + end).decode()
    assert " & " in cli("346d" + "ff" * 13 + "df16" + end).decode()
    source = "34" + low112 + "16" + end
    document = cli("--formal", source).decode()
    verify_text(temp / "width.evm", source, document.replace("uint112", "uint111"), 1)

    # A strict order can be impossible even when equality is possible.
    # Check the remaining price for the physical comparison, as well
    # as cases that must stay dependent on the actual operand.
    high = "7f" + "7f" + "ff" * 31
    low = "7f80" + "00" * 31
    for prefix in ("345f1910", "5f193411", "34" + high + "12", low + "3412",
                   high + "3413", "34" + low + "13", "3460ff1660ff10"):
        src = prefix + end
        data = artifact(src)
        formal = data["formal"]
        assert formal["reading"].endswith("return pack_bytes<uint256>(0)")
        rows = formal["certificate"]["rows"]
        [price] = [m for m in data["mapping"] if rows[m["step"]]["pc"] == len(prefix) // 2 - 1]
        assert price["role"] == "resource" and formal["text"][price["start"]:price["end"]] == "3"
        verify_text(temp / "extreme.evm", src, formal["text"])
    assert "255 ==" in cli("3460ff1660ff14" + end).decode()
    assert "254 <" in cli("3460ff1660fe10" + end).decode()
    assert "evm.sgt(0, " in cli("34" + low + "165f13" + end).decode()
    assert "evm.not(0) !=" in cli("345f191415" + end).decode()


def check_paid_empty_and_status(temp):
    # Exercise the compiled walker with a label in an otherwise closed
    # prefix. Check the mapped price token and both forms of replay.
    for source in ["6080604052600080fd", "60606040525b600080fdfe5b00", "60806040525b5f5ff3"]:
        data = artifact(source)
        formal = data["formal"]
        assert formal["reading"] == ('return hex""' if source.endswith("f3") else 'revert hex""')
        assert formal["certificate"]["kind"] == "structured"
        rows = formal["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        [price] = [m for m in data["mapping"] if m["role"] == "resource" and rows[m["step"]]["opcode"] == 0x52]
        fee = "memory(3, 64, 32, 0)"
        assert formal["text"][price["start"]:price["end"]] == fee
        if source.startswith("6060"):
            [label] = [m for m in data["mapping"] if rows[m["step"]]["pc"] == 5]
            assert formal["text"][label["start"]:label["end"]] == "1"
        assert verify(temp / "empty.json", data, source=source)["ok"]
        verify_text(temp / "empty.evm", source, formal["text"].replace(fee, "12"), 1)

    # The success word can be underneath an unrelated caller argument.
    # Only the duplicated status is converted to a Boolean guard.
    for op in ["f1", "f2", "f4", "fa"]:
        prefix = "34" + "5f" * (5 if op in ("f1", "f2") else 4) + "604d5a" + op
        dest = "17" if op in ("f1", "f2") else "16"
        source = prefix + "90811560" + dest + "57505f5260205ff35b5f5ffd"
        data = artifact(source)
        formal = data["formal"]
        assert re.search(r'let \((x\d+), _\) = evm\.\w+_into\(evm\.gas\(\), [^\n]+\n'
                         r'if !\(\1\) \{ revert hex"" \};', formal["reading"])
        assert 'return pack_bytes<uint256>(1)' in formal["reading"]
        assert 'bool.word(' not in formal["reading"]
        rows = formal["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        [price] = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x81]
        assert formal["text"][price["start"]:price["end"]] == "3"
        assert verify(temp / "copied.json", data, source=source)["ok"]
        other = cli(source.replace("908115", "908015")).decode()
        assert "if (x0 == 0)" in other
        assert re.search(r'let \((x\d+), _\) = evm\.\w+_into\(evm\.gas\(\), [^\n]+\n'
                         r'let (x\d+) = bool.word\(\1\);[^\n]*\n[^\n]*\nreturn pack_bytes<uint256>\(\2\)', other)


def check_branch_ranges(temp):
    # The edge theorems cover the values. These tests check the spelling,
    # native file replay and source links of each retained checkpoint.
    clean = [
        "346101008110600c575f5ffd5b60ff165f5260205ff3",
        "348060ff11600b575f5ffd5b60ff165f5260205ff3",
        "3461010081101560135760ff165f5260205ff35b5f5ffd",
        "34610100811080156015575060ff165f5260205ff35b505f5ffd",
    ]
    for src in clean:
        data = artifact(src)
        body = data["formal"]["reading"]
        assert "return pack_bytes<uint256>(x0)" in body and " & " not in body, body
        rows = data["formal"]["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        [price] = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0x16]
        assert price["role"] == "resource"
        assert data["formal"]["text"][price["start"]:price["end"]] == "3"
        assert verify(temp / "bit.json", data, source=src)["ok"]
    for src in [
        "346101018110600c575f5ffd5b60ff165f5260205ff3",  # 256 remains possible.
        "346101008112600c575f5ffd5b60ff165f5260205ff3",  # Signed comparison.
        "346101008110600c575f5ffd5b5f3560ff165f5260205ff3",  # Distinct word.
        "346101008110600e5760026011565b60015b5060ff165f5260205ff3",  # Rejoined.
    ]:
        assert "255 & " in cli(src).decode()
    repeated = "3480600714600b575f5ffd5b6007145f5260205ff3"
    assert "return pack_bytes<uint256>(1)" in cli(repeated).decode()
    # More than 32 destinations are present, but only two pass the guard.
    jump = "346100108110600c575f5ffd5b56" + "5b00" * 40
    data = artifact(jump)
    formal = data["formal"]
    assert 'if (x0 >= 16) { revert hex"" };' in formal["reading"]
    assert "x0 == 12" in formal["reading"] and "x0 == 14" in formal["reading"]
    assert "evm.stack_underflow(8)" in formal["reading"] and "evm.bad_jump()" in formal["reading"]
    assert "x0 == 16" not in formal["reading"]
    rows = formal["certificate"]["rows"]
    assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
    assert {r["pc"] for r in rows if r["opcode"] == 0x5b} == {12, 14}
    assert verify(temp / "guarded.json", data, source=jump)["ok"]
    verify_text(temp / "guarded.evm", jump, formal["text"])
    verify_text(temp / "guarded.evm", jump, formal["text"].replace("x0 >= 16", "x0 >= 17"), 1)

    # A repeated zero test can render a second dynamic destination
    # irrelevant. Keep its operand evaluation and the second JUMPI fee.
    src = "34806009575f3557005b00" + "5b00" * 40
    data = artifact(src)
    formal = data["formal"]
    assert "evm.calldataload(0)" in formal["reading"] and "evm.bad_branch" not in formal["reading"]
    rows = formal["certificate"]["rows"]
    [price] = [m for m in data["mapping"] if rows[m["step"]]["pc"] == 7]
    assert formal["text"][price["start"]:price["end"]] == "10"
    assert verify(temp / "skip.json", data, source=src)["ok"]
    assert "evm.bad_branch()" in cli("3480600657005b60015700").decode()
    assert "evm.bad_branch()" not in cli("3480600957600157005b00").decode()
    raw = cli("3480600657005b80600c57fe5b5f5260205ff3").decode()
    assert raw.count("x0 != 0") == 1 and "return pack_bytes<uint256>(x0)" in raw


def checked_regions(temp):
    # Theorems cover all execution paths. These assertions check native
    # spellings, the byte ranges consumed by the viewer, and file replay.
    cases = [
        # No labels, two valid labels, and a 0x5b inside PUSH data.
        # The skipped JUMPI path must have no bad destination check.
        ("5f3556", ["evm.bad_jump()"], ["if "]),
        ("5f35565b60aa5f5260205ff35b60bb5f5260205ff3",
         ["== 3", "== 12", "uint256>(170)", "uint256>(187)", "evm.bad_jump()"], []),
        ("5f3556605b5b00", ["== 5", "evm.bad_jump()"], ["== 4"]),
        ("5f35600716565b60015f5260205ff35b00", ["== 6", "evm.bad_jump()"], ["== 15"]),
        ("345f355760aa5f5260205ff35b60bb5f5260205ff3",
         ["== 0", "== 12", "evm.bad_branch()", "uint256>(170)", "uint256>(187)"], []),
        ("5f5f355760aa5f5260205ff35b60bb5f5260205ff3",
         ["uint256>(170)"], ["uint256>(187)", "evm.bad_branch()"]),
        ("60015f355760aa5f5260205ff35b60bb5f5260205ff3",
         ["uint256>(187)", "evm.bad_branch()"], ["uint256>(170)"]),
        # The caller remains in scope on both sides and across a loop.
        ("3334600a576011600d565b60225b015f5260205ff3",
         ["let x2 = if ", "(x2 + x0)"], ["tuple(", "let ("]),
        ("335f355b8015601057600190036003565b015f5260205ff3",
         ["mut x3 = x1", "loop -> uint256", "break x3", "(x2 + x0)"], ["tuple(", "mut ("]),
        # The retained value is the opposite of the tested bit.
        ("5f35158015600e575f5260205ff35b5f5260205ff3",
         ["if (evm.calldataload(0) != 0)", "uint256>(0)", "uint256>(1)"], ["bool.word("]),
        ("5f5f5f5f5f5f5ff11580156011575f5ffd5b5f5260205ff3",
         ["let (x0, _) = evm.call_into(", "if !(x0)", "uint256>(0)"], ["bool.word("]),
        ("5f3515155f5260205ff3", ["bool.word((evm.calldataload(0) != 0))"], ["bool.word((bool.word("]),
        # A stack cleanup may keep the call flag, keep an unrelated
        # caller word, or discard the flag before checking that word.
        ("60016002600360045f5f5f5f5f5f5ff193505050501515601d575f5ffd5b00",
         ["if !(x0)", "evm.call_into("], ["bool.word("]),
        ("3360015f5f5f5f60015f5ff19050156018575f5260205ff35b5f5ffd",
         ["if !(x1)", "return pack_bytes<uint256>(x0)"], ["bool.word("]),
        ("335f5f5f5f5f5f5ff1506010575f5ffd5b00",
         ["evm.call_into(", "if (x0 == 0)"], ["let (", "bool.word("]),
        ("5f35600914155f5260205ff3", ["bool.word((9 != evm.calldataload(0)))"], ["let "]),
        ("5f35600910155f5260205ff3", ["bool.word((9 >= evm.calldataload(0)))"], ["let "]),
        ("5f35600918155f5260205ff3", ["bool.word((9 == evm.calldataload(0)))"], [" ^ "]),
        # CREATE pushes an address on success and zero on failure.
        # The extra success bit must not replace the address on return.
        ("5f5f5ff08015600b5760015b6012575f5ffd5b5f5260205ff3",
         ["evm.create_from(", "if (x0 == 0)", "uint256>(x0)"], ["uint256>(1)"]),
        # Older compilers extract the selector with DIV and a redundant
        # mask. Check the actual DIV price and its slot in the source map.
        ("5f357c01" + "00"*28 + "900463ffffffff165f5260205ff3",
         ["evm.calldataload(0) >> 224"], [" / ", "0xffffffff &"]),
        ("5f3560e01c62ffffff165f5260205ff3", [">> 224", "0xffffff &"], []),
        # Readable partial constants still include the panic code and
        # are linked to the overlapping stores in the exported artifact.
        ("3450634e487b7160e01b5f52601160045260245ffd",
         ['revert (hex"4e487b71" ++ pack_bytes<uint256>(17))'], ["slice_zero_padded"]),
        ("345061abcd5f526002601ef3", ['return hex"abcd"'], ["slice_zero_padded"]),
        # A retained difference is a full word even when its immediate
        # branch could otherwise be abbreviated to an inequality.
        ("5f3560091880600c575f5ffd5b5f5260205ff3",
         ["(9 ^ evm.calldataload(0))"], ["(9 != evm.calldataload(0))"]),
        ("5f3560090360105760015f5260205ff35b5f5ffd",
         ["(9 != evm.calldataload(0))"], ["(9 - "]),
        ("5f358015600c5750602260015b6013575f5ffd5b5f5260205ff3",
         ["evm.calldataload(0) == 0", "uint256>(34)"], ["bool.word("]),
        # A narrower second mask must survive an intervening storage effect.
        ("5f3560ff168060005560ff165f5260205ff3",
         ["(255 & evm.calldataload(0))", "evm.sstore(0, x1)", "uint256>(x1)"], ["(255 & x1)"]),
        ("5f3560ff1680600055600f165f5260205ff3", ["(15 & x1)"], []),
        # Only the three right-aligned bytes come from code. The high
        # bytes of the preceding caller store remain unconstrained.
        ("335f526003600360025f350602602f01601d395f5160081c61ffff1656"
         "5b60ab5f5260205ff35b60cd5f5260205ff3001d71002675",
         ["evm.caller()", "% 2", "evm.code(), 47, 3", "evm.code(), 50, 3",
          "uint256>(171)", "uint256>(205)"], ["evm.bad_jump()"]),
        # An AND-indexed table and a right-aligned copy with a dirty
        # prefix. The selector and the actual shifted word are both tested.
        ("5f3560026001821660011b602801601e395f51565b5060ab5f5260205ff35b5060cd5f5260205ff30014001e",
         ["& 1", "evm.code(), 40, 2", "evm.code(), 42, 2", "uint256>(171)", "uint256>(205)"], []),
        ("345f525f3560e01c6007602c6019395f51818160181c1460033611166022575f5ffd5b6004355f5260205ff31234567890abcd",
         ["evm.callvalue()", ">> 24", "&&", "== 0x12345678", "abi.head(0)"], ["bool.word("]),
        ("5f3560e01c631234567881186018576004355f5260205ff35b5f5ffd",
         ["!= 0x12345678", "abi.head(0)"], [" ^ "]),
        # Different PUSH encodings for the zero address use their
        # physical sizes and prices. Both destinations must stay mapped.
        ("5f3560026002820660011b602901601e39600051565b5060ab5f5260205ff35b5060cd5f5260205ff30015001f",
         ["% 2", "evm.code(), 41, 2", "evm.code(), 43, 2", "uint256>(205)"], []),
        ("5f3560026001821660011b602a01601e3961000051565b5060ab5f5260205ff35b5060cd5f5260205ff300160020",
         ["& 1", "evm.code(), 42, 2", "evm.code(), 44, 2", "uint256>(205)"], []),
        ("335f526003600360025f350602603001601d3960005160081c61ffff16565b60ab5f5260205ff35b60cd5f5260205ff3001e71002775",
         ["evm.code(), 48, 3", "evm.code(), 51, 3", "uint256>(171)", "uint256>(205)"], ["evm.bad_jump()"]),
        # A bound holds after merging both arms only when each arm
        # supplies a suitable word. Preserve narrowing masks on demand.
        ("5f3560ff1634600e5760ab6010565b805b60ff165f5260205ff3",
         ["171", "return pack_bytes<uint256>(x3)"], ["255 & x3"]),
        ("5f3560ff1634600f576101ab6011565b805b60ff165f5260205ff3",
         ["427", "(255 & x3)"], []),
        ("5f3560ff1634600e5760ab6010565b805b600f165f5260205ff3",
         ["(15 & x3)"], []),
        ("5f3560ff1634600e5760ab6010565b805b610100105f5260205ff3",
         ["uint256>(0)"], ["bool.word("]),
        ("33805f5573" + "ff"*20 + "165f5260205ff3",
         ["evm.caller()", "evm.sstore(0, x0)", "uint256>(x0)"], ["cast<address>"]),
        ("33805f5560ff165f5260205ff3", ["evm.caller()", "evm.sstore(0, x0)", "255 & x0"], []),
        # Both direct and guarded negations preserve signed minimum.
        ("60075f35600e565b5f5260205ff35b5f811260175790565b6020905f036023565b90565b80600160ff1b14603157600e565b5f5ffd",
         ["evm.slt(", "0x8" + "0" * 63, "(0 - x0)"], []),
        ("60075f35600e565b5f5260205ff35b80600160ff1b14602d575f811260215790565b602a905f03600e565b90565b5f5ffd",
         ["evm.slt(", "0x8" + "0" * 63, "(0 - x0)"], []),
        ("60075f35600e565b5f5260205ff35b5f8082121560345760631982121560255750505f90565b602e825f03600e565b91505090565b509056",
         ["0x8" + "0" * 63, "(0 - x0)"], []),
        # 0 <= x < 10. Division still needs its zero check. For x > 0
        # the quotient cannot take the reciprocal path a second time.
        ("600e5f358060ff1c6038576015565b5f5260205ff35b5f600a821215603457"
         "602e82606481602957fe5b056015565b91505090565b5090565b5f5ffd",
         ["(x0 >> 255)", "if (x0 == 0) { invalid }", "evm.sdiv(100, x0)"], []),
    ]
    for source, required, forbidden in cases:
        data = artifact(source)
        doc = data["formal"]
        assert doc["status"] == "certified", doc
        text, reading = doc["text"], doc["reading"]
        assert all(x in reading for x in required) and not any(x in reading for x in forbidden), reading
        assert cli(source).decode().removesuffix("\n") == reading
        rows = doc["certificate"]["rows"]
        assert {m["step"] for m in data["mapping"]} == set(range(len(rows)))
        prices = payment_spans(text)
        spans = []
        for m in data["mapping"]:
            if m["role"] == "resource":
                span = (m["start"], m["end"])
                assert prices[span] == fixture_price(source, rows, m["step"]), (m, source)
                spans.append(span)
        assert spans == sorted(set(spans))
        verify_text(temp / "region.evm", source, text)
        assert verify(temp / "region.json", data, source=source)["ok"]
        if "abi.head(0)" in required:
            [entry] = data["layouts"]
            assert entry["selector"] == "0x12345678" and entry["params"][0]["offset"] == 4
            view = reading[entry["readingStart"]:entry["readingEnd"]]
            assert "0x12345678" in view and "&&" not in view
            if ">> 24" in required:
                assert reading.count("== 0x12345678") == 2
                # The selected field has its own origin. Rewriting the
                # first literal alone must invalidate exact text replay.
                verify_text(temp / "changed.evm", source, text.replace("0x12345678", "0x12345679", 1), 1)
        if "evm.calldataload(0) >> 224" in required:
            div = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 4
                   and m["role"] == "value"]
            assert len(div) == 1 and rows[div[0]["step"]]["gas"] == 5
            assert ">> 224" in reading[div[0]["readingStart"]:div[0]["readingEnd"]]
        if source == "5f5f5f5f5f5f5ff11580156011575f5ffd5b5f5260205ff3":
            assert "@gas(2, 2, 2, 2, 2, 2, 2)" in text
            assert [prices[s] for s in spans[:7]] == ["2"] * 7
            first, past = spans[3]
            verify_text(temp / "region.evm", source, text[:first] + "3" + text[past:], 1)
            verify_text(temp / "region.evm", source, text.replace("2, 2", "2) @gas(2", 1), 1)


def check_padded_range(data, fn):
    # The old pair of setup expressions, both image alternatives and
    # the single shared cursor read now have distinct declaration spans.
    doc = data["formal"]
    text, reading = doc["text"], doc["reading"]
    rows = doc["certificate"]["rows"]
    body, calls = fn["body"], fn["calls"]
    assert len(calls) == 9
    raw = text[body["start"]:body["end"]]
    hold, rest = raw.split("} else {")
    write, joined = rest.split("};")
    assert hold.strip() == ("let x3 = (x1 + x2);\n"
                            "  let x4 = @gas(3, 3, 3) (31 & x1);\n"
                            "  let (x10, x11) = @gas(3, 3, 3, 10) if (x4 == 0) {\n"
                            "    (x3, x0)")
    price = "memory(3, x5, 32, 0)"
    assert write.count(price) == 2 and write.index(price) < write.index("exponent(10, x7)") < write.rindex(price)
    assert "@gas(3, 3, 3, 2) ((32 + x5), x9)" in write
    assert joined.strip() == (
        "let x12 = @gas(1, 2, 3, 2, 2, 2, 2, 2, 2, 3, 3, memory(3, 64, 32, 0)) "
        "unpack_bytes<uint256>(slice_zero_padded(x11, 64, 32));\n"
        "  let x13 = @gas(3, 3, 3) (x10 - x12);\n"
        "  (x12, x13, x11)")
    inside = [m for m in data["mapping"] if body["start"] <= m["start"] < body["end"]]
    jumps = set()
    for opcode, role, term in [(0x01, "value", "(x1 + x2)"),
                               (0x16, "value", "(31 & x1)"),
                               (0x57, "statement", "(x4 == 0)"),
                               (0x51, "value", "slice_zero_padded(x0, x5, 32)"),
                               (0x0a, "value", "evm.exp(256, "),
                               (0x52, "statement", "overlay(x0, x5,"),
                               (0x51, "value", "slice_zero_padded(x11, 64, 32)"),
                               (0x03, "value", "(x10 - x12)")]:
        hits = [m for m in inside if rows[m["step"]]["opcode"] == opcode and m["role"] == role
                and term in text[m["start"]:m["end"]]]
        assert len(hits) == len({m["step"] for m in hits}) == len(calls), term
        for m in hits:
            assert m["precision"] == "direct"
            assert term in reading[m["readingStart"]:m["readingEnd"]]
            if opcode == 0x57:
                jumps.add(m["step"])
            if opcode == 0x0a:
                [cost] = [c for c in inside if c["step"] == m["step"] and c["role"] == "resource"]
                assert text[cost["start"]:cost["end"]] == "exponent(10, x7)"
                assert cost["end"] < m["start"]
    for step in jumps:
        setup = [m for m in inside if step - 3 <= m["step"] < step]
        assert [rows[m["step"]]["opcode"] for m in setup] == [0x80, 0x15, 0x61]
        assert all(m["role"] == "resource" and text[m["start"]:m["end"]] == "3" for m in setup)
    for call in calls:
        line = reading[:call["readingStart"]].splitlines()[-1]
        slots = re.fullmatch(r" *let \((x\d+), (x\d+), (x\d+)\) = ", line)
        assert slots and len(set(slots.groups())) == 3
        assert reading[call["readingEnd"]:].splitlines()[1].strip() == f"buffer = {slots[3]};"
        locs = [m for m in data["mapping"] if call["start"] <= m["start"] < call["end"]]
        assert all(m["role"] == "resource" for m in locs)
        assert [text[m["start"]:m["end"]] for m in locs] == list("122223233")
        jumps.remove(locs[-1]["step"] + 8)
    assert not jumps


def check_padding_choice(data, fn):
    # The final partial word needs an update only on the nonempty arm.
    # Check physical positions in both projections for each occurrence.
    doc = data["formal"]
    text, reading = doc["text"], doc["reading"]
    rows = doc["certificate"]["rows"]
    body, calls = fn["body"], fn["calls"]
    assert len(calls) == 9
    raw = text[body["start"]:body["end"]]
    hold, write = raw.split("} else {")
    assert hold.strip() == "if (x1 == 0) {\n    (x1, x2, x0)"
    price = "memory(3, x3, 32, 0)"
    assert write.count(price) == 2
    assert write.index(price) < write.index("exponent(10, x5)") < write.rindex(price)
    assert "@gas(3, 3, 3, 2) (x1, (32 + x3), x7)" in write
    inside = [m for m in data["mapping"] if body["start"] <= m["start"] < body["end"]]
    jumps = set()
    for opcode, role, term in [(0x57, "statement", "(x1 == 0)"),
                               (0x51, "value", "slice_zero_padded(x0, x3, 32)"),
                               (0x0a, "value", "evm.exp(256, "),
                               (0x52, "statement", "overlay(x0, x3,")]:
        hits = [m for m in inside if rows[m["step"]]["opcode"] == opcode and m["role"] == role]
        assert len(hits) == len({m["step"] for m in hits}) == len(calls)
        for m in hits:
            assert m["precision"] == "direct"
            assert term in text[m["start"]:m["end"]]
            assert term in reading[m["readingStart"]:m["readingEnd"]]
            if opcode == 0x57:
                jumps.add(m["step"])
            if opcode == 0x0a:
                [cost] = [c for c in inside if c["step"] == m["step"] and c["role"] == "resource"]
                assert text[cost["start"]:cost["end"]] == "exponent(10, x5)"
                assert cost["end"] < m["start"]
    for call in calls:
        # The three setup costs belong to this invocation. The fourth
        # fee stays at the call. The test moves into the declaration.
        local = [m for m in data["mapping"] if call["start"] <= m["start"] < call["end"]]
        assert [rows[m["step"]]["opcode"] for m in local] == [0x80, 0x15, 0x61]
        assert all(m["role"] == "resource" and text[m["start"]:m["end"]] == "3" for m in local)
        jumps.remove(local[-1]["step"] + 1)
        line = reading[:call["readingStart"]].splitlines()[-1]
        slots = re.fullmatch(r" *let \((x\d+), (x\d+), (x\d+)\) = ", line)
        assert slots and len(set(slots.groups())) == 3
        assert reading[call["readingEnd"]:].splitlines()[1].strip() == f"buffer = {slots[3]};"
    assert not jumps


def check_guarded_choices(data, gates, errors):
    # The two REVERT PCs share only the caller statement. Check their
    # distinct payloads separately in check_error_windows.
    if not gates and not errors:
        return
    [failure] = errors
    formal = data["formal"]
    reading = formal["reading"]
    rows = formal["certificate"]["rows"]

    def locations(pc):
        hits = [m for m in data["mapping"]
                if rows[m["step"]]["pc"] == pc and m["role"] == "statement"]
        assert len(hits) == 60
        return {(m["readingStart"], m["readingEnd"]) for m in hits}

    assert sorted(len(g["calls"]) for g in gates) == [12, 16, 32]
    assert len(failure["calls"]) == 60
    first = locations(19926)
    checks = locations(20100)
    exits = {(u["readingStart"] - 7, u["readingEnd"]) for u in failure["calls"]}
    assert len(exits) == 60 and exits == locations(20006) == locations(20202)
    assert len(first) == 3 and len(checks) == 60
    for gate in gates:
        body = gate["body"]
        code = formal["text"][body["start"]:body["end"]]
        # One payment at the join, after the two independent alternatives.
        price = "@gas(1, 3, 3, 2, 3, 2, 3, 3, 3, 3, 10)"
        assert code.count(price) == 1
        assert (code.index("@gas(1, 3, 3) (") < code.index("@gas(3, 3, 3, 8) (")
                < code.index(price) < code.index("(0, 0, false)"))
        start = body["readingStart"] + len("if ")
        end = reading.index(" {", start)
        assert (start, end) in first
        for call in gate["calls"]:
            lo, hi = call["readingStart"], call["readingEnd"]
            actual = reading[lo:hi]
            inputs = actual[actual.index("(") + 1:-1].split(", ")
            test = re.sub(r"\bx(\d+)\b", lambda m: inputs[int(m[1])], reading[start:end])
            names = reading[reading.rindex("let (", 0, lo) + 5:lo - 4]
            if ".." in names:
                second = "x" + str(int(names.split("..")[0][1:]) + 1)
            else:
                second = names.split(", ")[1]
            word = f"cast<address>({second})" if "cast<address>(" in test else second
            check = f"({word} != 0)"
            fail = f"revert f{failure['id']}(buffer, {test})"
            mark = reading.index("(", hi)
            assert reading[hi:mark].strip() == ";"
            assert reading.startswith(f"({check} || {fail});", mark)
            assert (mark + 1, mark + 1 + len(check)) in checks
            pos = mark + 1 + len(check) + len(" || ")
            assert (pos, pos + len(fail)) in exits


def nested_calls(data):
    # An inner invocation has one physical span in a declaration. Its
    # operations still account for every use of the enclosing function.
    doc = data["formal"]
    text, reading = doc["text"], doc["reading"]
    defs = doc["certificate"]["functions"]
    rows = doc["certificate"]["rows"]
    nested = {}
    for fn in defs:
        for call in fn["calls"]:
            owners = [g for g in defs if g["body"]["start"] <= call["start"] < g["body"]["end"]]
            if not owners:
                continue
            [outer] = owners
            body = outer["body"]
            assert fn["id"] < outer["id"] and call["end"] <= body["end"]
            assert body["readingStart"] <= call["readingStart"] < call["readingEnd"] <= body["readingEnd"]
            assert call["start"] not in nested
            nested[call["start"]] = outer
            word = f"f{fn['id']}(x0, x1, x2)"
            assert text[call["start"]:call["end"]] == reading[call["readingStart"]:call["readingEnd"]] == word
            assert text[body["start"]:body["end"]].startswith(
                f"let (x6, x7) = {word};\n"
                "  let x8 = @gas(3, 3, 2, 2, 2, 2, 2, 8, 1, 3, 3) cast<address>(x6);\n"
                "  let x9 = @gas(3, 3, 3, 3, 3, 3, memory(3, 64, 32, 0)) "
                "unpack_bytes<uint256>(slice_zero_padded(x7, 64, 32));")
            assert len(outer["calls"]) == 6 and len(fn["calls"]) == 25
            for declaration, opcode, term, count in [
                    (fn, 0x20, "evm.keccak256(", 2 * (len(fn["calls"]) - 1 + len(outer["calls"]))),
                    (outer, 0x16, "cast<address>(x6)", len(outer["calls"])),
                    (outer, 0x51, "slice_zero_padded(x7, 64, 32)", len(outer["calls"]))]:
                span = declaration["body"]
                links = [m for m in data["mapping"] if span["start"] <= m["start"] < span["end"]
                         and m["role"] == "value" and rows[m["step"]]["opcode"] == opcode
                         and term in text[m["start"]:m["end"]]]
                assert len(links) == len({m["step"] for m in links}) == count
                for m in links:
                    assert term in reading[m["readingStart"]:m["readingEnd"]]
            for site in outer["calls"]:
                word = f"f{outer['id']}("
                rhs = reading[site["readingStart"]:site["readingEnd"]]
                assert re.fullmatch(r"f\d+\(buffer(?:, x\d+){5}\)", rhs)
                prices = "@gas(1, 3, 2, 3, 3, 2, 8, 1, 3, 3, memory(3, 64, 32, 0)) "
                assert text[site["start"]:site["end"]] == word + prices + rhs[len(word):]
    return nested


def router_roundtrip(temp):
    # Integration boundary for a large native document with nested loops.
    # The corpus runner measures the time budget separately on the host.
    source = (Path(__file__).parent / "Fixtures/router02.hex").read_text().strip()
    data = artifact(source)
    formal = data["formal"]
    assert formal["status"] == "certified", formal.get("reason")
    for word in ("while ", "x6 = (x6 - 32)", "if !(", "evm.staticcall_into(", "evm.call_into(", "evm.keccak256("):
        assert word in formal["reading"], word
    assert "@gas(" not in formal["reading"]
    assert "@inline" not in formal["reading"] and "@use(" not in formal["reading"]
    assert formal["text"].count("@inline ") == formal["text"].count("@use(") > 0
    assert formal["text"].count("@frame(") == formal["reading"].count("revert abi.error_") > 0
    # A repeated range has one real declaration and several distinct
    # invocations. Body prices can be shared. Leading prices cannot.
    helpers = formal["certificate"]["functions"]
    assert len(helpers) == formal["text"].count("\nfn f") > 0
    assert any(len(fn["calls"]) >= 10 for fn in helpers)
    scalar_blocks = 0
    word_copies = []
    reply_buffers = []
    checked_choices = []
    image_choices = []
    nested = nested_calls(data)
    handoffs = image_inputs(data)
    assert len(handoffs) == 41
    guarded_choices = []
    paired_errors = []
    for i, fn in enumerate(helpers):
        assert fn["id"] == i and len(fn["calls"]) >= 2
        node = fn["body"]
        value = formal["reading"][node["readingStart"]:node["readingEnd"]]
        reply_buffer = value.startswith("if (x0 == 0) {") and (
            "slice(x2, 0, x8)" in value or "slice(x2, 0, x0)" in value)
        if reply_buffer:
            reply_buffers.append(fn)
        checked = value.startswith("if ") and "(0, false)" in value
        if checked:
            checked_choices.append(fn)
        image_choice = value.startswith("if (x1 == 0) {") and "(x1, x2, x0)" in value and "overlay(" in value
        padded_range = value.startswith("let x3 = (x1 + x2);") and "(31 & x1)" in value and "overlay(" in value
        if image_choice or padded_range:
            image_choices.append(fn)
        guarded = value.startswith("if ") and "(0, 0, false)" in value and " = if " in value
        if guarded:
            guarded_choices.append(fn)
        paired = value.startswith("if x1 {") and "abi.error_" in value
        if paired:
            paired_errors.append(fn)
        pure_choice = value.startswith("if ") and not (reply_buffer or checked or image_choice or paired)
        copy_loop = value.startswith("mut (x4, x5, x6, x11) = (x1, x2, x3, x0);\n  while (x6 >= 32) {")
        if copy_loop:
            word_copies.append(fn)
            assert "buffer" not in value
            assert "x4 = (32 + x4);\n    x5 = (32 + x5);\n    x6 = (x6 - 32)" in value
            assert "evm.exp(256, (32 - x6))" in value and value.endswith("(x18, x19, x17)")
        forwarded = value == "slice(x1, 0, x0)"
        # Linear scalar calls carry the original prices on their first word.
        # Determine the form from actual operands, independently of the header.
        # A local byte formal passed by an earlier declaration is not
        # evidence that this function has an all-word argument list.
        use = next((u for u in fn["calls"] if u["start"] not in nested), fn["calls"][0])
        first_call = formal["reading"][use["readingStart"]:use["readingEnd"]]
        linear = (use["start"] not in nested and use["start"] not in handoffs and
                  value.startswith("let ") and first_call.startswith(f"f{i}(x"))
        if linear:
            scalar_blocks += 1
            assert not re.search(r"\bbuffer\b", value)
            assert value.startswith("let x" + str(first_call.count(", ") + 1) + " = ")
        for view, first, past in [("text", "start", "end"), ("reading", "readingStart", "readingEnd")]:
            payload = formal[view].encode()
            block = fn["body"]
            prefix = payload[:block[first]].splitlines()[-2]
            first_type = "uint256" if pure_choice or reply_buffer or forwarded or linear else "bytes"
            assert prefix.startswith(f"fn f{i}(x0: {first_type}".encode())
            assert payload[block[past]:block[past] + 4] == b"\n}\n\n"
            last = block[past]
            for use in fn["calls"]:
                assert last < use[first] < use[past] <= len(payload)
                invocation = payload[use[first]:use[past]]
                assert invocation.startswith(f"f{i}(".encode()) and invocation.endswith(b")")
                if use["start"] in nested:
                    assert prefix == (f"fn f{i}(x0: bytes, x1: uint256, x2: uint256) -> "
                                      "(uint256, bytes) {").encode()
                    assert invocation == f"f{i}(x0, x1, x2)".encode()
                elif linear:
                    actual = formal["reading"][use["readingStart"]:use["readingEnd"]]
                    assert re.fullmatch(r"f\d+\(x\d+(?:, x\d+)*\)", actual)
                    assert actual.count(", ") + 1 == prefix.count(b": uint256")
                    mark = f"f{i}("
                    if view == "text":
                        assert invocation.startswith((mark + "@gas(").encode())
                        assert invocation.endswith((") " + actual[len(mark):]).encode())
                    else:
                        assert invocation.decode() == actual
                elif reply_buffer:
                    assert prefix == (f"fn f{i}(x0: uint256, x1: bytes, x2: bytes) -> "
                                      "(uint256, uint256, bytes) {").encode()
                    expected = f"f{i}(evm.returndatasize(), buffer, evm.returndata())".encode()
                    if view == "text":
                        assert invocation.startswith(f"f{i}(@gas(".encode())
                        assert invocation.endswith(b") " + expected.split(b"(", 1)[1])
                    else:
                        assert invocation == expected
                elif checked:
                    assert prefix == (f"fn f{i}(x0: bytes, x1: uint256, x2: uint256) -> "
                                      "(uint256, bool) {").encode()
                    actual = formal["reading"][use["readingStart"]:use["readingEnd"]].encode()
                    assert re.fullmatch(rb"f\d+\(buffer, x\d+, x\d+\)", actual)
                    if view == "text":
                        assert invocation.startswith(f"f{i}(@gas(".encode())
                        assert invocation.endswith(b") " + actual[actual.index(b"buffer, "):])
                    else:
                        assert invocation == actual
                elif image_choice or padded_range:
                    assert prefix == (f"fn f{i}(x0: bytes, x1: uint256, x2: uint256) -> "
                                      "(uint256, uint256, bytes) {").encode()
                    actual = formal["reading"][use["readingStart"]:use["readingEnd"]].encode()
                    assert re.fullmatch(rb"f\d+\(buffer, x\d+, x\d+\)", actual)
                    charge = b"@gas(1, 2, 2, 2, 2, 3, 2, 3, 3, 3)" if padded_range else b"@gas(3, 3, 3, 10)"
                    expected = actual.replace(b"buffer", charge + b" buffer") if view == "text" else actual
                    assert invocation == expected
                elif paired:
                    assert prefix == f"fn f{i}(x0: bytes, x1: bool) -> bytes {{".encode()
                    assert re.fullmatch(rb"f\d+\(buffer, \([^\n]+ != [^\n]+\)\)", invocation)
                elif guarded:
                    actual = formal["reading"][use["readingStart"]:use["readingEnd"]]
                    assert prefix.endswith(b") -> (uint256, uint256, bool) {")
                    assert re.fullmatch(r"f\d+\(x\d+(?:, x\d+)*\)", actual)
                    assert actual.count(", ") + 1 == prefix.count(b": uint256")
                    if view == "text":
                        mark = f"f{i}("
                        assert invocation.startswith((mark + "@gas(").encode())
                        assert invocation.endswith((") " + actual[len(mark):]).encode())
                    else:
                        assert invocation.decode() == actual
                elif pure_choice:
                    assert re.fullmatch(rb"f\d+\(x\d+(?:, x\d+)*\)", invocation)
                    assert invocation.count(b", ") + 1 == prefix.count(b": uint256")
                elif copy_loop:
                    image = handoffs.get(use["start"], b"buffer")
                    actual = formal["reading"][use["readingStart"]:use["readingEnd"]].encode()
                    word = rb"(?:x\d+|\d+|\(32 \+ x\d+\))"
                    assert re.fullmatch(rb"f\d+\(" + image + rb", " + word + rb", " + word + rb", " + word + rb"\)", actual)
                    if view == "text":
                        assert invocation.startswith(f"f{i}(@gas(".encode())
                        assert invocation.endswith(b") " + actual[actual.index(b"(") + 1:])
                elif forwarded and view == "reading":
                    assert invocation == f"f{i}(evm.returndatasize(), evm.returndata())".encode()
                elif view == "reading":
                    image = handoffs.get(use["start"], b"buffer")
                    assert re.fullmatch(rb"f\d+\(" + image + rb"(?:, x\d+)*\)", invocation)
                last = use[past]
    assert scalar_blocks > 0
    [padding] = image_choices
    if formal["reading"].startswith("if ", padding["body"]["readingStart"]):
        check_padding_choice(data, padding)
    else:
        check_padded_range(data, padding)
    check_guarded_choices(data, guarded_choices, paired_errors)
    check_short_circuit_sites(data, 16032, 16037, 16042)
    # A shared loop retains its own paid load and store in the formal
    # declaration. Every physical repetition must still have a mapping.
    check_shared_indices(data, [3, 14], 4, handoffs)
    [copy_fn] = word_copies
    assert len(copy_fn["calls"]) == 22
    node = copy_fn["body"]
    loop = formal["text"][node["start"]:node["end"]]
    load = "memory(3, x4, 32, 0)"
    store = "memory(3, x5, 32, 0)"
    # Both parts read x11. Identical spelling must still target the
    # correct load on either side of the while boundary.
    before, after = loop.split("\n  };\n  ", 1)
    boundary = node["start"] + len(before)
    assert before.index(load) < before.index(store)
    assert after.index("exponent(10, x12)") < after.index(load) < after.index(store)
    assert after.count(store) == 2
    rows = formal["certificate"]["rows"]
    # Each paid length now has the same physical spelling. Keep the
    # ADD charge before MLOAD and the final two DUPs and SUB after it.
    text, reading = formal["text"], formal["reading"]
    term = "((x3 + x2) - x18)"
    start = text.index(f"let x19 = @gas(3, 3, 3) {term};", node["start"], node["end"])
    load_at = text.index("memory(3, 64, 32, 0)", text.index("let x18 =", node["start"], start), start)
    end = text.index(";", start)
    positions = [m for m in data["mapping"] if start <= m["start"] < end]
    add_prices = {m["step"]: m for m in data["mapping"] if m["role"] == "resource"
                  and node["start"] <= m["start"] < load_at}
    assert len(positions) == 4 * len(copy_fn["calls"])
    for i in range(0, len(positions), 4):
        group = positions[i:i+4]
        assert [rows[m["step"]]["opcode"] for m in group] == [0x01, 0x80, 0x83, 0x03]
        assert [m["role"] for m in group] == ["value", "resource", "resource", "value"]
        assert [text[m["start"]:m["end"]] for m in group] == ["(x3 + x2)", "3", "3", term]
        assert [reading[m["readingStart"]:m["readingEnd"]] for m in group] == ["(x3 + x2)", term, term, term]
        add, dup1, dup4, sub = group
        price = add_prices[add["step"]]
        assert text[price["start"]:price["end"]] == "3"
        assert rows[dup1["step"] - 1]["opcode"] == 0x51
        assert dup1["step"] + 1 == dup4["step"] == sub["step"] - 1
        assert dup1["end"] < dup4["start"] < sub["start"]
    for use in copy_fn["calls"]:
        pos = use["readingStart"]
        lhs = reading[reading.rfind("\n", 0, pos) + 1:pos]
        offset, length, image = re.fullmatch(r" *let \((x\d+), (x\d+), (x\d+)\) = ", lhs).groups()
        install, call = reading[use["readingEnd"]:].splitlines()[1:3]
        assert install.strip() == f"buffer = {image};"
        assert "evm.call_into(" in call and f"buffer.view({offset}, {length})" in call
    # The ADD after the decoder guard cancels a subtraction from the
    # sampled calldata size. Follow its value to the first surviving
    # bounds check and keep all three prices in execution order.
    offset_sites = [m for m in data["mapping"] if 0x4FE <= rows[m["step"]]["pc"] <= 0x500]
    fees = sorted((m for m in offset_sites if m["role"] == "resource"), key=lambda m: m["start"])
    assert [rows[m["step"]]["pc"] for m in fees] == [0x4FE, 0x4FF, 0x500]
    assert all(formal["text"][m["start"]:m["end"]] == "3" for m in fees)
    assert all(u["end"] < v["start"] for u, v in zip(fees, fees[1:]))
    [operand] = [m for m in offset_sites if m["step"] == fees[-1]["step"] and m["role"] == "value"]
    assert fees[-1]["end"] < operand["start"]
    for view, lo, hi in (("text", "start", "end"), ("reading", "readingStart", "readingEnd")):
        assert formal[view][operand[lo]:operand[hi]] == "x0"
        assert formal[view][:operand[lo]].endswith(" + 32) > ")

    # Moving a copy length and a repeated CALLDATASIZE into a slice
    # does not move their distinct fees into the caller's first use.
    assert formal["reading"].count("evm.calldatasize()") == 1
    for pc, price in ((16397, "5"), (16399, "2")):
        hits = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]
        values = [m for m in hits if m["role"] == "value"]
        fees = {m["step"]: m for m in hits if m["role"] == "resource"}
        assert len(values) == len(fees) == len({v["start"] for v in values}) == 4
        for v in values:
            fee = fees[v["step"]]
            assert formal["text"][fee["start"]:fee["end"]] == price
            assert fee["end"] < v["start"]
            arg = formal["text"][v["start"]:v["end"]]
            assert arg == formal["reading"][v["readingStart"]:v["readingEnd"]]
            if pc == 16399:
                assert arg == "x0"
                assert formal["reading"][:v["readingStart"]].endswith("evm.calldata(), ")
            else:
                assert re.fullmatch(r"x\d+", arg)
                assert formal["reading"][:v["readingStart"]].endswith("evm.calldata(), x0, ")

    # The shared helper returned the array header. Its later use is a
    # local operand, while the original memory expansion is still paid.
    reads = [m for m in data["mapping"] if rows[m["step"]]["pc"] == 17464]
    values = [m for m in reads if m["role"] == "value"]
    fees = {m["step"]: m for m in reads if m["role"] == "resource"}
    assert len(values) == len(fees) == len({m["start"] for m in values}) == 6
    for m in values:
        fee = fees[m["step"]]
        assert re.fullmatch(r"memory\(3, x\d+, 32, 0\)", formal["text"][fee["start"]:fee["end"]])
        word = formal["text"][m["start"]:m["end"]]
        assert word == formal["reading"][m["readingStart"]:m["readingEnd"]]
        assert re.fullmatch(r"x\d+", word)
        assert formal["reading"][m["readingEnd"]:].startswith(" - 2)")

    # An eliminated cursor has two distinct uses inside shared bodies.
    # Each physical copy must open its own first call argument. A formal
    # parameter of a different function would jump to a different use.
    for pc in (16367, 18071):
        locations = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]
        values = [m for m in locations if m["role"] == "value"]
        charges = {m["step"]: m for m in locations if m["role"] == "resource"}
        assert len(values) == len(charges) == len({m["start"] for m in values}) == 4
        for pos in values:
            price = charges[pos["step"]]
            assert formal["text"][price["start"]:price["end"]] == "memory(3, 64, 32, 0)"
            assert price["end"] < pos["start"]
            [call] = [use for fn in helpers for use in fn["calls"]
                      if use["readingStart"] <= pos["readingStart"] < use["readingEnd"]]
            image = handoffs.get(call["start"], b"buffer").decode()
            assert re.search(r"buffer = f\d+\(" + image + r", $", formal["reading"][:pos["readingStart"]])
            name = formal["reading"][pos["readingStart"]:pos["readingEnd"]]
            assert re.fullmatch(r"x\d+", name) and name == formal["text"][pos["start"]:pos["end"]]
    # The checked helper reports failure as a flag. The throw remains
    # in the real caller. A zero result is distinct from a decode failure.
    [decoder] = checked_choices
    assert len(decoder["calls"]) == 13
    decoder_body = decoder["body"]
    solution = formal["text"][decoder_body["start"]:decoder_body["end"]]
    assert "(x1, true)" in solution and "(1, true)" in solution
    assert "revert" not in solution and "@gas(3, 3) (0, false)" in solution
    assert solution.count("memory(3, x2, 32, 0)") == 2
    assert solution.index("(0, false)") < solution.index("memory(3, x4, 32, 0)")
    links = [m for m in data["mapping"] if decoder_body["start"] <= m["start"] < decoder_body["end"]]
    for opcode, role in [(0x57, "statement"), (0x51, "value")]:
        hits = {m["step"] for m in links if m["role"] == role and rows[m["step"]]["opcode"] == opcode}
        assert len(hits) == len(decoder["calls"]) * 3
    exits = [m for m in data["mapping"] if rows[m["step"]]["opcode"] == 0xfd and m["role"] == "statement"]
    for use in decoder["calls"]:
        source_line = formal["reading"][:use["readingStart"]].splitlines()[-1]
        match = re.fullmatch(r" *let \((x\d+), (x\d+)\) = ", source_line)
        assert match and match[1] != match[2]
        assert formal["reading"][use["readingEnd"]:].splitlines()[1].strip() == (
            f'if !({match[2]}) {{ revert hex"" }};')
        end = formal["text"].index("};", use["end"])
        [site] = [m for m in exits if use["end"] < m["start"] < end]
        assert formal["text"][site["start"]:site["end"]] == 'revert hex""'
        assert formal["reading"][site["readingStart"]:site["readingEnd"]] == 'revert hex""'
        jump = site["step"] - 3
        assert rows[jump]["opcode"] == 0x57
        [guard] = [m for m in links if m["step"] == jump]
        assert ">= 32" in formal["reading"][guard["readingStart"]:guard["readingEnd"]]
        assert all(any(m["step"] == i and m["role"] == "resource" for m in links)
                   for i in (jump + 1, jump + 2))
    for old, new in [("(0, false)", "(0, true)"), ("@gas(3, 3) (0,", "@gas(3, 4) (0,")]:
        verify_text(temp / "check-result.evm", source,
                    formal["text"].replace(solution, solution.replace(old, new, 1), 1), code=1)
    # A reply with no bytes keeps the incoming memory and the original
    # sentinel. The nonempty arm pays for three further size samples, both
    # stores and the strict copy, in their original order.
    [reply] = reply_buffers
    assert len(reply["calls"]) == 22
    region = reply["body"]
    source_code = formal["text"]
    capture = source_code[region["start"]:region["end"]]
    assert "(x0, 96, x1)" in capture and "(x0, x3, x10)" in capture
    reading = formal["reading"][region["readingStart"]:region["readingEnd"]]
    stored = "let x8 = x0;" in reading
    width = "x8" if stored else "x0"
    if stored:
        charges = ["2) x0;", "memory(3, 64, 32, 0)", "@gas(2) x0;",
                   "memory(3, x3, 32, 0)", "@gas(2) x0;"]
        sample_meter = "@gas(2) x0"
    else:
        assert "let x7 = overlay(overlay(x1, 64," in reading
        assert "let x5 =" not in reading and "let x8 =" not in reading
        charges = ["@inline x5 = @gas(", ", 2) @gas(", "memory(3, 64, 32, 0)", "abi.dynamic_size(x0)",
                   "let x7 = @gas(2) @gas(", "memory(3, x3, 32, 0)", "pack_bytes<uint256>(x0)",
                   "@inline x9 = @gas(2) @gas(", "(x3 + 32)"]
        sample_meter = "@gas(2) @gas("
    charges = ["memory(3, 64, 32, 0)", *charges, f"reply_range(3, x9, 0, {width}, 3)"]
    after = 0
    for charge in charges:
        after = capture.index(charge, after) + len(charge)
    shared = [m for m in data["mapping"] if region["start"] <= m["start"] < region["end"]]
    def reply_steps(op, role, where=shared):
        return [m for m in where if rows[m["step"]]["opcode"] == op and m["role"] == role]
    for opcode, role, count in [(0x57, "statement", 1), (0x3d, "value", 3), (0x51, "value", 1),
                                (0x52, "statement", 2), (0x3e, "statement", 1)]:
        links = reply_steps(opcode, role)
        assert len(links) == len({m["step"] for m in links}) == count * len(reply["calls"])
    fees = {m["step"]: m for m in reply_steps(0x3d, "resource")}
    assert len(fees) == 3 * len(reply["calls"])
    for m in reply_steps(0x3d, "value"):
        cost = fees[m["step"]]
        assert source_code[cost["start"]:cost["end"]] == "2"
        assert cost["end"] < m["start"] and source_code[m["start"]:m["end"]] == "x0"
        assert formal["reading"][m["readingStart"]:m["readingEnd"]] == "x0"
        assert (cost["readingStart"], cost["readingEnd"]) == (m["readingStart"], m["readingEnd"])
    # Check which x0 each original sample owns. A move to another x0
    # must fail even if the resource and value are moved together.
    anchors = ["abi.dynamic_size(", "pack_bytes<uint256>(", "let x8 = " if stored else "slice(x2, 0, "]
    expected = [region["readingStart"] + reading.index(part + "x0") + len(part) for part in anchors]
    samples = sorted(reply_steps(0x3d, "value"), key=lambda m: m["step"])
    assert [m["readingStart"] for m in samples] == expected * len(reply["calls"])
    for m in reply_steps(0x3e, "statement"):
        assert f"slice(x2, 0, {width})" in source_code[m["start"]:m["end"]]
        assert f"slice(x2, 0, {width})" in formal["reading"][m["readingStart"]:m["readingEnd"]]
    by_site = reply_steps(0x3d, "value", data["mapping"])
    for site in reply["calls"]:
        [sample] = [m for m in by_site if site["start"] <= m["start"] < site["end"]]
        assert source_code[sample["start"]:sample["end"]] == "evm.returndatasize()"
    for before, after in [(sample_meter, sample_meter.replace("(2)", "(3)")), (f"x9, 0, {width}", f"x9, 1, {width}"),
                          (f"slice(x2, 0, {width})", f"slice(x1, 0, {width})"),
                          ("(x0, 96, x1)", "(x0, 97, x1)")]:
        bad = capture.replace(before, after, 1)
        assert bad != capture
        verify_text(temp / "reply-buffer.evm", source, source_code.replace(capture, bad, 1), code=1)
    # In two shared routines the array length already satisfies an
    # upper guard and the later minimum of two. The rejected revert
    # blocks disappear. Each JUMPI retains its own price and source PC.
    rejected = {16359, 16361, 16362, 18063, 18065, 18066}
    assert not any(row["pc"] in rejected for row in rows)
    # The same physical routine has both first visits and repeated
    # checks. A branch skipped during one visit remains live in others.
    for pc, visits, repeats in ((19926, 73, 13), (20100, 73, 13), (11633, 6, 2)):
        checks = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]
        assert len({m["step"] for m in checks}) == len(checks) == visits
        paid = [m for m in checks if m["role"] == "resource"]
        assert len(paid) == repeats and all(formal["text"][m["start"]:m["end"]] == "10" for m in paid)
        assert sum(m["role"] == "statement" for m in checks) == visits - repeats
    assert not any(line.strip() == "();" for line in formal["reading"].splitlines())
    for pc in (16358, 16389, 18062, 18093):
        checks = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc]
        assert len(checks) == len({m["step"] for m in checks}) == 4
        assert all(rows[m["step"]]["opcode"] == 0x57 and m["role"] == "resource"
                   and formal["text"][m["start"]:m["end"]] == "10" for m in checks)
    inside = [m for m in data["mapping"] if node["start"] <= m["start"] < node["end"]]
    # Each physical copy keeps the complete word loop, then computes
    # the mask and reads both partial words from the loop's last image.
    for opcode, role, terms in [
        (0x51, "value", [(True, "slice_zero_padded(x11, x4, 32)"), (False, "slice_zero_padded(x11, x4, 32)"),
                         (False, "slice_zero_padded(x11, x5, 32)"), (False, "slice_zero_padded(x17, 64, 32)")]),
        (0x52, "statement", [(True, "x11 = overlay(x11, x5,"), (False, "overlay(x11, x5,")]),
        (0x0a, "value", [(False, "evm.exp(256, ")]),
    ]:
        uses = [m for m in inside if m["role"] == role and rows[m["step"]]["opcode"] == opcode]
        assert len({m["step"] for m in uses}) == len(terms) * len(copy_fn["calls"])
        for earlier, term in terms:
            linked = [m for m in uses if (m["start"] < boundary) == earlier and
                      term in formal["text"][m["start"]:m["end"]]]
            assert len(linked) == len({m["step"] for m in linked}) == len(copy_fn["calls"])
            for m in linked:
                assert term in formal["reading"][m["readingStart"]:m["readingEnd"]]
    # These three values used to be elements of one tuple. The prices
    # stay together before the first update, including the final JUMP.
    # This source decrements the length by adding a negative word.
    for opcode, role, term in [(0x57, "statement", "(x6 >= 32)"), (0x01, "value", "(32 + x4)"),
                               (0x01, "value", "(32 + x5)"), (0x01, "value", "(x6 - 32)"),
                               (0x56, "resource", "x4 = (32 + x4)")]:
        hits = [m for m in inside if m["start"] < boundary and m["role"] == role and
                rows[m["step"]]["opcode"] == opcode and formal["reading"][m["readingStart"]:m["readingEnd"]] == term]
        assert len(hits) == len({m["step"] for m in hits}) == len(copy_fn["calls"])
        assert all(formal["text"][m["start"]:m["end"]] == ("8" if opcode == 0x56 else term) for m in hits)
    for old, new in [(store, load), ("exponent(10, x12)", "exponent(10, x6)"),
                     ("slice_zero_padded(x11, x4", "slice_zero_padded(x0, x4")]:
        assert old in loop
        # The last of the two source reads is the masked tail.
        at = loop.rindex(old) if old.startswith("slice") else loop.index(old)
        altered = loop[:at] + new + loop[at+len(old):]
        verify_text(temp / "word-loop.evm", source, formal["text"].replace(loop, altered, 1), code=1)
    assert "x11 = overlay(x11, x5," in formal["reading"] and "abi.cursor(buffer)" in formal["reading"]
    # The same address ordering decision is used under different prices.
    # Check both taken paths, their independent gas lists and actual callers.
    token = "0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2"
    if guarded_choices:
        [sorter] = [fn for fn in guarded_choices if formal["reading"].startswith(
            f"if (x0 != {token})", fn["body"]["readingStart"])]
    else:
        [sorter] = [fn for fn in helpers if formal["reading"].startswith(
            f"if (x0 < {token})", fn["body"]["readingStart"])]
    body = sorter["body"]
    order = formal["text"][body["start"]:body["end"]]
    assert f"if (x0 < {token})" in order
    assert f"@gas(1, 3, 3) ({token}, x0, true)" in order
    assert f"@gas(3, 3, 3, 8) (x0, {token}, false)" in order
    assert len(sorter["calls"]) == 12
    bindings = re.findall(r"let \(([^)]+)\) = f" + str(sorter["id"]) + r"\(x\d+\);", formal["reading"])
    assert sum(names.endswith(", _") for names in bindings) == 11
    assert "x28..x30" in bindings
    # There are still two independently ordered sets of checkpoints
    # for the one caller that keeps the result bit. The second set
    # must have its own seven links, even inside an outlined call.
    paid = sorted((m for m in data["mapping"] if m["role"] == "resource"), key=lambda m: m["step"])
    prices = [formal["text"][m["start"]:m["end"]] for m in paid]
    choices = [s for s in prices if s.startswith("branch(x30, ")]
    assert choices == [f"branch(x30, {k}, 0)" for k in (1, 3, 3)] + [
        f"branch(x30, 0, {k})" for k in (3, 3, 3, 8)]
    assert sum(s.startswith("branch(") for s in prices) == 91
    changed = order.replace("@gas(1, 3, 3)", "@gas(1, 3, 4)")
    verify_text(temp / "choice.evm", source, formal["text"].replace(order, changed, 1), code=1)
    # The checked result of CALL is the left operand. Only failure reads
    # the reply and reverts with the helper's bytes.
    assert re.search(r"let \(x(\d+), _\) = evm\.call_into\([^\n]*\n\s*"
                     r"\(x\1 \|\| revert f\d+\(evm\.returndatasize\(\), evm\.returndata\(\)\)\);",
                     formal["reading"])
    assert "bool.word((bool.word(" not in formal["reading"]
    assert "unless " not in formal["reading"] and "unless " not in formal["text"]
    assert re.search(r"revert f\d+\(evm\.returndatasize\(\), evm\.returndata\(\)\)", formal["reading"])
    assert re.search(r"if \(0x2751cec == x\d+\)", formal["reading"])
    assert not re.search(r"if [^\n]+ \{\s*1\s*\} else \{\s*0\s*\}", formal["reading"])
    assert "abi.packed_store<address, address>" in formal["reading"]
    for expression in ("(0x23b872dd << 224)", "(255 << 248)",
                       "(0x5c69bee701ef814a2b6a3edd4b1652cb9cc5aa6f << 96)"):
        assert expression in formal["reading"] and expression in formal["text"]
    for pc, layout in [(16682, "address, address"), (16808, "bytes1, address, uint256, bytes32")]:
        matches = [loc for loc in data["mapping"] if loc["role"] == "value" and
                   formal["certificate"]["rows"][loc["step"]]["pc"] == pc]
        assert matches
        for loc in matches:
            view = formal["reading"][loc["readingStart"]:loc["readingEnd"]]
            assert f"abi.packed_window<{layout}>" in view, view
    assert len(data["layouts"]) == 24
    positions = {(layout["selector"], p["word"]): p
                 for layout in data["layouts"] for p in layout["params"]}
    assert len(positions) == 119
    for layout in data["layouts"]:
        arm = layout["branch"]
        for start, end in [("start", "end"), ("readingStart", "readingEnd")]:
            assert layout[end] <= arm[start] < arm[end]
            assert all(arm[start] <= p[start] < p[end] <= arm[end] for p in layout["params"])
    booleans = {position for position, p in positions.items() if p["candidate"] == "bool"}
    assert booleans == {("0x2195995c", 7), ("0x5b0d5984", 6), ("0xded9382a", 6)}
    assert all("boolean" in positions[p]["evidence"] for p in booleans)
    arrays = [p for f in data["layouts"] for p in f["params"] if p["candidate"] == "address[]"]
    assert len(arrays) == 11 and all(p["stride"] == 32 for p in arrays)
    rows = formal["certificate"]["rows"]
    assert {loc["step"] for loc in data["mapping"]} == set(range(len(rows)))
    assert formal["text"].encode() == cli("--formal", "--stdin", stdin=source.encode())
    verify_text(temp / "router.evm", source, formal["text"])
    verify_text(temp / "router.evm", source, formal["text"].replace("fn f0(", "fn f9999(", 1), 1)
    check_error_windows(temp, data)


def main():
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "artifact.json"
        structured_contracts(path.parent)
        check_layouts(path.parent)
        check_abi_types(path.parent)
        check_shared_transfers(path.parent)
        check_prefixed_words(path.parent)
        check_adjacent_gas(path.parent)
        check_account_tests(path.parent)
        check_layout_evidence(path.parent)
        check_budget_and_call_frames(path)
        check_forwarded_replies(path.parent)
        check_paired_addresses()
        check_private_image()
        check_shared_decisions(path.parent)
        check_repeated_checks(path.parent)
        check_loop_recheck_sites(path.parent)
        check_overlapping_loop(path.parent)
        check_image_inputs(path.parent)
        check_overlay_handoffs(path.parent)
        check_word_loops(path.parent)
        check_copy_window(path.parent)
        check_bounded_words(path.parent)
        check_buffer_rewrites(path.parent)
        check_adjacent_words(path)
        check_shared_computations(path.parent)
        check_reload_sites(path.parent)
        check_recovered_words(path.parent)
        check_guarded_images(path.parent)
        check_scalar_helpers(path.parent)
        check_reply_functions(path.parent)
        check_shared_returns(path.parent)
        check_memory_labels(path.parent)
        check_frame_returns(path.parent)
        check_carry_targets(path.parent)
        check_shifted_table(path.parent)
        check_shifted_records(path.parent)
        check_frame_continuations(path.parent)
        check_retained_length(path.parent)
        check_closed_transfer(path.parent)
        check_repeated_pair(path.parent)
        check_reused_words(path.parent)
        check_paid_guards(path.parent)
        check_combined_guards(path.parent)
        check_counter_updates(path.parent)
        check_field_comparisons(path.parent)
        check_interval_positions(path.parent)
        check_branch_ranges(path.parent)
        check_paid_empty_and_status(path.parent)
        check_repeated_casts(path.parent)
        check_short_constants(path.parent)
        checked_regions(path.parent)
        check_shared_errors(path.parent)
        check_storage_and_constants(path.parent)
        router_roundtrip(path.parent)
        check_stream()
        check_exports(path)
        check_exact_artifact(path)
        check_origins(path)
        check_tampering(path)
        check_unsupported(path)
        check_dispatcher(path)
    print("PASS native reading and formal exports, artifact replay, byte origins and tamper rejection")


if __name__ == "__main__":
    main()
