"""Native wire and offline-checker regressions across the JSON boundary."""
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


def main():
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "artifact.json"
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
    print("PASS native artifact, certified/fallback outputs and selective tamper rejection")


if __name__ == "__main__":
    main()
