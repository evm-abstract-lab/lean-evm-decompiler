"""Exercise the native CLI, JSON serialization, byte offsets and replay reports.

Lean covers the producer's semantic contract. These checks cover the bytes
delivered through each input mode and the coordinates consumed by the viewer.
"""
import copy
import json
import re
from pathlib import Path
import subprocess
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin/decompile"
HEADER = "evm-lang osaka message evm64\n"
SUM = "60296001015f5260205ff3"


def cli(*args, code=0, stdin=None):
    result = subprocess.run([BIN, *args], input=stdin, capture_output=True)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout


def artifact(source):
    data = json.loads(cli("--artifact", source))
    assert set(data) == {"versions", "source", "sourceKeccak256", "formal",
                         "hir", "disassembly", "mapping", "layouts"}
    assert data["versions"]["schema"] == "evm-decompiler-artifact"
    assert data["versions"]["producer"] == "lean-evm-decompiler"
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


def check_exports(path):
    data = artifact(SUM)
    formal = data["formal"]
    text = formal["text"]
    reading = formal["reading"]
    assert reading == "return pack_bytes<uint256>((1 + 41))"
    assert text == HEADER + "@gas(3, 3, 3, 2, 6, 3, 2, 0) " + reading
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
                    text.replace("6, ", "", 1), text.replace("2, 6", "3, 5")]:
        assert changed != text
        verify_text(document, SUM, changed, 1)

    source = "60205f205f5260205ff3"
    charged = "5f50" + source
    plain = artifact(source)["formal"]
    extra = artifact(charged)["formal"]
    assert plain["reading"] == extra["reading"] == "return evm.keccak256(bytes.zeros(32))"
    assert plain["text"] == HEADER + "@gas(3, 2, 39, 2, 3, 3, 2, 0) " + plain["reading"]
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

    # Account for repeated costs separately. Each occurrence must point
    # to its own digits, including the zero-cost terminal instruction.
    resources = sorted((m for m in mapping if m["role"] == "resource"), key=lambda m: m["step"])
    assert len(resources) == len(rows)
    prefix = (HEADER + "@gas(").encode()
    for i, (loc, row) in enumerate(zip(resources, rows)):
        pc = row["pc"]
        assert row["opcode"] == raw[pc] and row["width"] == instructions[pc]["end"] - pc
        if i:
            prefix += b", "
        assert loc["step"] == i and loc["start"] == len(prefix)
        prefix += str(row["gas"]).encode()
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
            formal["text"] = formal["text"].replace("6, ", "5, ")
            formal["certificate"]["rows"][4]["gas"] = 5
        else:
            bad["versions"]["language"] = "other"
        report = verify(path, bad, 1)
        assert report["behavior"] == "rejected", (change, report)
        if change == "junk":
            assert report["wholeTextParsed"] is False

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


def check_unsupported(path):
    for src, pc, reason in [("f1", 0, "underflow"), ("54", 0, "underflow"),
                            ("5f3556", 2, "unresolved jump")]:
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
    assert actual["text"].count("@gas(5)") == 2
    verify_text(path, wide, actual["text"].replace("@gas(5)", "@gas(3)", 1), code=1)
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
    assert real["formal"]["status"] == "certified"
    assert "loop" in real["formal"]["reading"] and "evm.sstore" in real["formal"]["reading"]
    assert "cast<address>(" in real["formal"]["reading"]
    assert "buffer.view(" in real["formal"]["reading"]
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

    proxy = "363d3d373d3d3d363d73" + "11"*20 + "5af43d82803e903d91602b57fd5bf3"
    for source, uses in [
        ("346007575f5ffd5b00", ["unless (evm.callvalue() != 0)", 'revert hex""', "stop"]),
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
        ("5f3580156014575b8015601457600190036007565b5f5260205ff3", ["break tuple(", "loop", "continue"]),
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
                 "slice(evm.returndata(),", "unless ", "revert slice_zero_padded", "return slice_zero_padded"]),
    ]:
        data = artifact(source)
        formal = data["formal"]
        assert formal["status"] == "certified" and formal["certificate"]["kind"] == "structured", formal
        assert all(use in formal["reading"] for use in uses), formal["reading"]
        assert cli(source).decode().rstrip("\n") == formal["reading"]
        assert formal["text"] == cli("--formal", source).decode()
        assert formal["text"].startswith(HEADER + '@code(hex"' + source + '")\n')
        assert verify(path, data, source=source)["ok"]
        for loc in (entry for entry in data["mapping"] if entry["role"] == "resource"):
            row = formal["certificate"]["rows"][loc["step"]]
            charge = row["gas"]
            if row["opcode"] == 0x51:
                # A forwarded load has no expression. The span still selects
                # the entire memory fee, including its offset and word size.
                offset = {"345f525f515f5260205ff3": 0, "336000526040516040510160205260406000f3": 64}[source]
                charge = f"memory({charge}, {offset}, 32, 0)"
            assert formal["text"][loc["start"] - 5:loc["end"] + 2] == f"@gas({charge}) "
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
            assert formal["text"].count("@gas(memory(3, 0, 32, 0))") == 3
        if source == "336000526040516040510160205260406000f3":
            assert formal["reading"].count("slice_zero_padded(x1, 64, 32)") == 1
            assert formal["text"].count("@gas(memory(3, 64, 32, 0))") == 2
            writer = next(loc for loc in data["mapping"] if loc["origins"][0]["kind"] == "byte-writer")
            span = formal["reading"][writer["readingStart"]:writer["readingEnd"]]
            assert span == "pack_bytes<uint256>(evm.caller())"
            assert formal["text"][writer["start"]:writer["end"]] == "pack_bytes<uint256>(@use(x0))"
            verify_text(path.with_suffix(".evm"), source, formal["text"].replace("@use(x0)", "x0"), 1)
            verify_text(path.with_suffix(".evm"), source, formal["text"].replace("@inline x0", "let x0"), 1)
            edited = formal["text"].replace("@gas(memory(3, 64, 32, 0)) ", "", 1)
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
            for node in [layout, *layout["params"]]:
                visible = data["formal"]["reading"].encode()[node["readingStart"]:node["readingEnd"]]
                full = data["formal"]["text"].encode()[node["start"]:node["end"]]
                if b"@use(" in full:
                    assert re.fullmatch(rb"\(0x70cc73e8 == @use\(x[0-9]+\)\)", full)
                    assert visible == b"(0x70cc73e8 == (evm.calldataload(0) >> 224))"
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
            assert formal["text"][site["start"]:].startswith(f"@gas(memory(3, {offset}, 32, 0))")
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
    assert "evm.staticcall_into(" in view and "buffer.view(" in view
    assert verify(path, frame, source=src)["ok"]
    assert "abi.packed_store" not in artifact(src.replace("81600401", "81600501"))["formal"]["reading"]


def check_error_windows(temp, data):
    # The same source sites can occur in many inlined contexts. Check both
    # projections using the source PC instead of fixing lexical names.
    formal = data["formal"]
    rows = formal["certificate"]["rows"]
    for pc, mode, message in [(20006, "copy", "UniswapV2Library: IDENTICAL_ADDRESSES"),
                              (3670, "words", "UniswapV2Router: EXPIRED")]:
        hits = [m for m in data["mapping"] if rows[m["step"]]["pc"] == pc and m["role"] == "statement"]
        assert hits
        for loc in hits:
            text = formal["text"][loc["start"]:loc["end"]]
            visible = formal["reading"][loc["readingStart"]:loc["readingEnd"]]
            assert text == visible == f'revert abi.error_{mode}(buffer, ascii"{message}")'
            assert f'ascii"{message}"' in text and "overlay(" not in text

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


def router_roundtrip(temp):
    # Integration boundary for a large native document with nested loops.
    # The corpus runner measures the time budget separately on the host.
    source = (Path(__file__).parent / "Fixtures/router02.hex").read_text().strip()
    data = artifact(source)
    formal = data["formal"]
    assert formal["status"] == "certified", formal.get("reason")
    for word in ("loop ", "continue", "unless ", "evm.staticcall_into(", "evm.call_into(", "evm.keccak256("):
        assert word in formal["reading"], word
    assert "@gas(" not in formal["reading"]
    assert "@inline" not in formal["reading"] and "@use(" not in formal["reading"]
    assert formal["text"].count("@inline ") == formal["text"].count("@use(") > 0
    assert formal["text"].count("@frame(") == formal["reading"].count("revert abi.error_") > 0
    assert "set x" in formal["reading"] and "abi.cursor(buffer)" in formal["reading"]
    assert re.search(r"if \(0x2751cec == x\d+\)", formal["reading"])
    assert not re.search(r"if [^\n]+ \{\s*1\s*\} else \{\s*0\s*\}", formal["reading"])
    assert "abi.packed_store<address, address>" in formal["reading"]
    for pc, layout in [(16682, "address, address"), (16808, "bytes1, address, uint256, bytes32")]:
        matches = [loc for loc in data["mapping"] if loc["role"] == "value" and
                   formal["certificate"]["rows"][loc["step"]]["pc"] == pc]
        assert matches
        for loc in matches:
            view = formal["reading"][loc["readingStart"]:loc["readingEnd"]]
            assert f"abi.packed_window<{layout}>" in view, view
    assert len(data["layouts"]) == 24
    arrays = [p for f in data["layouts"] for p in f["params"] if p["candidate"] == "address[]"]
    assert len(arrays) == 11 and all(p["stride"] == 32 for p in arrays)
    rows = formal["certificate"]["rows"]
    assert {loc["step"] for loc in data["mapping"]} == set(range(len(rows)))
    assert formal["text"].encode() == cli("--formal", "--stdin", stdin=source.encode())
    verify_text(temp / "router.evm", source, formal["text"])
    check_error_windows(temp, data)


def main():
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "artifact.json"
        structured_contracts(path.parent)
        check_layouts(path.parent)
        check_budget_and_call_frames(path)
        router_roundtrip(path.parent)
        check_exports(path)
        check_origins(path)
        check_tampering(path)
        check_unsupported(path)
        check_dispatcher(path)
    print("PASS native reading and formal exports, artifact replay, byte origins and tamper rejection")


if __name__ == "__main__":
    main()
