"""Native CLI, exported bytes and replayed origins beyond Lean's JSON theorem."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin/decompile"


def artifact(source):
    return json.loads(subprocess.check_output([BIN, "--artifact", source]))


def verify(path, data, code=0, source=None):
    path.write_text(json.dumps(data))
    cmd = [BIN, "verify", path]
    if source is not None:
        cmd += ["--source", source]
    result = subprocess.run(cmd, capture_output=True, text=True)
    assert result.returncode == code, (result.stderr, result.stdout)
    return json.loads(result.stdout)


def verify_text(path, source, text, code=0):
    path.write_bytes(text.encode("utf-8"))
    result = subprocess.run([BIN, "verify-text", path, "--source", source],
                            capture_output=True, text=True)
    assert result.returncode == code, (source, text, result.stdout, result.stderr)


def check_expression_exports(path):
    # The document verifier accepts an equivalent expression. The full JSON
    # verifier additionally binds the exact document selected by the producer.
    source = "60296001015f5260205ff3"
    data = artifact(source)
    formal = data["formal"]["text"]
    expression = data["expressionText"]
    assert expression.startswith("evm-lang/2 osaka pure\n") and " + " in expression
    assert formal.endswith("0x" + "00"*31 + "2a")
    assert verify(path, data, source=source)["ok"]
    document = path.with_suffix(".evm")
    bytecode = path.with_suffix(".hex")
    bytecode.write_text("0x" + source + "\n")
    for flag, text in [("--formal", formal), ("--expression", expression)]:
        assert subprocess.check_output([BIN, flag, source]) == text.encode("utf-8")
        assert subprocess.check_output([BIN, flag, "--file", bytecode]) == text.encode("utf-8")
        assert subprocess.check_output([BIN, flag, "--stdin"], input=source.encode()) == text.encode("utf-8")
        assert not text.endswith("\n")
        verify_text(document, source, text)
        assert subprocess.run([BIN, "verify-text", document], capture_output=True).returncode == 2
        verify_text(document, source, text + "\n", 1)
        verify_text(document, "00", text, 1)
    before_exit = expression.rsplit("\n", 1)[0]
    alternate = before_exit + "\nreturn gas 0 pack_bytes<uint256>(42)"
    assert alternate != expression
    verify_text(document, source, alternate)
    # The final 32 bits contain 42. Rebinding x0 to the first 112 bits
    # changes the result, even though both layouts are well-formed.
    split = (before_exit + "\nreturn gas 0 let (_, _, x0) = "
             "unpack_bits<uint112, uint112, uint32>(42); pack_bytes<uint256>(x0)")
    verify_text(document, source, split)
    verify_text(document, source, split.replace("(_, _, x0)", "(x0, _, _)"), 1)
    for changed in [alternate.replace("(42)", "(43)"),
                    alternate.replace("return gas", "revert gas"),
                    alternate.replace("charge 3\n", "", 1),
                    alternate.replace("uint256", "uint248"),
                    before_exit + '\nreturn gas 0 slice_zero_padded(hex"", 0, int256(-1))']:
        assert changed != alternate
        verify_text(document, source, changed, 1)
    for changed in [None, alternate, expression + "\n", 1]:
        report = verify(path, {**data, "expressionText": changed}, 1, source)
        assert report["behavior"] == "rejected" and report["mismatches"] == ["expressionText"]
    # STOP has a formal frame document but no returned byte expression.
    # An unsupported interaction has neither. Neither may print a substitute.
    for src in ["00", "f1"]:
        assert artifact(src)["expressionText"] is None
        result = subprocess.run([BIN, "--expression", src], capture_output=True)
        assert result.returncode == 1 and result.stdout == b""
    assert subprocess.run([BIN, "--formal", "f1"], capture_output=True).returncode == 1


def check_origins(path):
    # Expected PCs below are physical instruction starts. MCOPY reads all
    # three original writers, even though the destination overlaps the source.
    cases = [
        ("60296001015f5260205ff3", "00"*31 + "2a",
         {"immediate": {0, 2}, "computed-value": {4}, "memory-writer": {6}}),
        ("60015f536002600153600360025360035f60015e60045ff3", "01010203",
         {"memory-writer": {3, 8, 13}, "memory-copy": {19}}),
        ("602a5f525f5160205260206020f3", "00"*31 + "2a",
         {"memory-writer": {3, 8}, "memory-reader": {5}}),
        ("60615f5360015f205f5260205ff3",
         "3ac225168df54212a25c1c01fd35bebfea408fdac2e31ddd6f80a4bbf9a5f1cb",
         {"memory-writer": {3, 9}, "keccak": {7}}),
    ]
    for source, expected, dependencies in cases:
        data = artifact(source)
        assert data["formal"]["status"] == "certified", (source, data["formal"])
        assert verify(path, data, source=source)["mapping"] == "replayed"
        raw = bytes.fromhex(source)
        text = data["formal"]["text"].encode("utf-8")
        instructions = {row["pc"]: row for row in data["disassembly"]}
        [value] = [loc for loc in data["mapping"] if loc["role"] == "value"]
        assert text[value["start"]:value["end"]].decode() == "0x" + expected, (source, text)
        for loc in data["mapping"]:
            assert loc["precision"] == ("conservative" if loc["role"] == "value" else "direct")
            for origin in loc["origins"]:
                pc = origin["pc"]
                ins = instructions[pc]
                assert origin["hirIndex"] == pc < len(data["hir"]["statements"])
                assert pc <= origin["start"] < origin["end"] <= ins["end"] <= len(raw)
                if origin["kind"] == "immediate":
                    assert origin["start"] == pc + 1 and origin["end"] == ins["end"]
                else:
                    assert origin["start"] == pc and origin["end"] == pc + 1
        for kind, required in dependencies.items():
            actual = {o["pc"] for o in value["origins"] if o["kind"] == kind}
            assert required <= actual, (source, kind, required, actual)
        value["precision"] = "direct"
        report = verify(path, data, 1, source)
        assert report["behavior"] == "certified" and report["mapping"] == "rejected"


def main():
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "artifact.json"
        check_expression_exports(path)
        check_origins(path)
        stop = artifact("00")
        charged = artifact("5f5000")
        assert stop["formal"]["text"].endswith("stop gas 0")
        assert charged["formal"]["text"].endswith("charge 2\ncharge 2\nstop gas 0")
        for src, expected in [("60015f5260205ff3", "01"), ("602a5f5260205ffd", "2a"),
                              ("60115f526022601f536002601ef3", "0022")]:
            current = artifact(src)
            assert current["formal"]["text"].endswith(expected)
            assert verify(path, current, source=src)["behavior"] == "certified"
        good = artifact("60015f5260205ff3")
        assert good["formal"]["certificate"]["rows"][2]["gas"] == 6
        assert good["formal"]["text"].endswith("0x" + "00"*31 + "01")
        assert verify(path, good, 1, source="00")["identity"] is False
        for transform in ("wrong return", "drop charge", "trailing junk", "different source", "wrong profile", "version"):
            bad = copy.deepcopy(good)
            if transform == "wrong return":
                bad["formal"]["text"] = bad["formal"]["text"][:-1] + "0"
            if transform == "drop charge":
                bad["formal"]["text"] = bad["formal"]["text"].replace("charge 6\n", "", 1)
            if transform == "trailing junk":
                bad["formal"]["text"] += "\nunparsed"
            if transform == "different source":
                bad["source"] = "0x602a5f5260205ff3"
            if transform == "wrong profile":
                bad["formal"]["certificate"]["profile"] = "evm64"
            if transform == "version":
                bad["versions"]["language"] = "other"
            report = verify(path, bad, 1)
            assert report["behavior"] == "rejected", transform
            if transform == "trailing junk":
                assert report["wholeTextParsed"] is False
        for kind in ("mapping", "disassembly", "hir"):
            bad = copy.deepcopy(good)
            if kind == "mapping":
                bad[kind][-1]["origins"][0]["pc"] = 9000
            elif kind == "disassembly":
                bad[kind][0]["end"] += 1
            else:
                bad[kind]["statements"][0]["baseGas"] += 1
            report = verify(path, bad, 1)
            assert report["behavior"] == "certified" and report["mapping"] == "rejected"
            assert report["mismatches"] == [kind]
        for src, pc, reason in [("f1", 0, "opcode outside"), ("61ab", 0, "truncated PUSH"),
                                ("5f", 1, "missing explicit"), ("5000", 0, "underflow"), ("005b", 0, "unmapped bytes")]:
            data = artifact(src)
            assert data["formal"]["pc"] == pc and reason in data["formal"]["reason"]
            assert data["hir"]["source"] == data["source"] and data["mapping"] == []
            assert verify(path, data)["behavior"] == "hir-only"
        short = artifact("61ab")["disassembly"]
        assert short[0]["bytes"] == "0x61ab" and short[0]["end"] == 2 and short[0]["immediate"] == "0xab"
    print("PASS native v1/v2 documents, artifact replay, byte origins and selective tamper rejection")


if __name__ == "__main__":
    main()
