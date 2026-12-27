"""Native ABI hint tests for branch selection, both byte projections and replay.

The Lean theorems cover the comparison arithmetic and order-independent
array join. These inputs exercise the actual emitter and metadata lookup.
Run with python3 -B Tests/layout_hints.py after building decompile.
"""
from pathlib import Path
import tempfile

from formal_artifact import artifact, verify


ENTRY = "5f3560e01c6312345678146011575f80fd5b"
HEAD = ENTRY + "600435"
RETURN = "5f5260205ff3"


def push(n):
    data = n.to_bytes(max(1, (n.bit_length() + 7) // 8), "big")
    return f"{95 + len(data):02x}" + data.hex()


def branch(test, otherwise, taken):
    dest = len(test + otherwise) // 2 + 3
    assert dest < 256
    return test + f"60{dest:02x}57" + otherwise + "5b" + taken


def params(code):
    doc = artifact(code)
    assert doc["formal"]["status"] == "certified"
    [layout] = doc["layouts"]
    return layout["params"]


def excerpts(doc, record):
    for view, lo, hi in (("text", "start", "end"), ("reading", "readingStart", "readingEnd")):
        data = doc["formal"][view].encode()
        assert 0 <= record[lo] < record[hi] <= len(data)
        yield data[record[lo]:record[hi]].decode()


def check_padding():
    def shifted(width, tail="15", load="80"):
        return branch(HEAD + load + push(width) + "1c" + tail, "5f5ffd", RETURN)

    for width, kind in ((24, "uint24"), (160, "address")):
        [p] = params(shifted(width))
        assert p["candidate"] == kind and p["bits"] == width
        assert p["evidence"] == ["head", "validated"]  # No AND instruction.
    for code in (shifted(0), shifted(161), shifted(256), shifted(160, "")):
        assert params(code)[0]["candidate"] == "unknown"
    first, second = params(shifted(160, load="602435"))
    assert (first["candidate"], second["candidate"]) == ("unknown", "address")

    # A second extraction above the low slice suggests packed data.
    mask = push(2**64 - 1) + "16"
    assert params(HEAD + mask + RETURN)[0]["candidate"] == "uint64"
    [p] = params(HEAD + "8060401c" + mask + "90" + mask + "01" + RETURN)
    assert p["candidate"] == "unknown" and {"conflict", "mask"} <= set(p["evidence"])


def check_product(path):
    def scaled(k, factor, delta=0):
        limit = (2**256 - 1) // k + delta
        return HEAD + "80" + push(limit) + "1090" + push(factor) + "0201" + RETURN

    code = scaled(1000, 1000)
    doc = artifact(code)
    [p] = doc["layouts"][0]["params"]
    assert p["candidate"] == "uint256" and p["bits"] is None and "byUse" in p["evidence"]
    assert all(t == "abi.head(0)" for t in excerpts(doc, p))
    check, multiply = p["uses"]
    assert [(u["role"], u["operation"]) for u in (check, multiply)] == [
        ("unsigned", "<"), ("arithmetic", "*")]
    assert all(hex((2**256 - 1) // 1000) in t and " < " in t for t in excerpts(doc, check))
    assert all("1000 * " in t for t in excerpts(doc, multiply))
    assert verify(path, doc, source=code)["layouts"] == "replayed"
    check["readingStart"] += 1
    bad = verify(path, doc, 1, code)
    assert bad["mismatches"] == ["layouts"] and bad["behavior"] == "certified"

    cutoff = push((2**256 - 1) // 1000) + "10"
    times = push(1000) + "02" + RETURN
    for test in (scaled(1000, 999), scaled(1000, 1000, 1), scaled(256, 256),
                 branch(HEAD + "34", cutoff + RETURN, times),
                 branch(HEAD + "80" + cutoff, "5f5ffd", times)):
        assert params(test)[0]["candidate"] == "unknown"


def check_arms():
    # A word forwarded verbatim may have a numerical interpretation only
    # inside a sign-dependent arm. Keep both of its real operation links.
    def guarded(copy, sign):
        return branch(HEAD + copy + "5f602435" + sign, "00", "8034119003" + RETURN)

    mixed = params(guarded("805f52", "13"))[0]
    assert mixed["candidate"] == "unknown"
    assert {u["role"] for u in mixed["uses"]} == {"unsigned", "arithmetic"}
    assert params(guarded("", "13"))[0]["candidate"] == "uint256"
    assert params(guarded("805f52", "11"))[0]["candidate"] == "uint256"

    # Only the optional arm writes the value. Storage and MUL alone
    # supply no direct unsigned operation.
    doc = artifact(branch(HEAD + "34", "805f55", "600702" + RETURN))
    [p] = doc["layouts"][0]["params"]
    assert p["candidate"] == "unknown"
    stored, arithmetic = p["uses"]
    assert stored["role"] == "stored" and arithmetic["role"] == "arithmetic"
    assert all(t.startswith("evm.sstore(") for t in excerpts(doc, stored))

    # The same length read reaches two arms. An incompatible copy size
    # blocks the shape. The header and its physical location survive.
    base = HEAD + "600401803534"
    copy = "906020015f3700"
    [one] = params(branch(base, "00", copy))
    assert one["kind"] == "bytes" and one["stride"] == 1
    [mixed] = params(branch(base, "602002" + copy, copy))
    assert mixed["kind"] == "unknown" and mixed["evidence"] == ["head", "base"]

    # The copied array has a common length before the fork. Check the
    # actual copy displacement, including a one-byte near miss.
    start = ENTRY + "604051600435600401803560200290602001826020013734"
    for offset, expected in ((32, "address[]"), (33, "unknown[]")):
        read = push(offset) + "0151" + push(2**160 - 1) + "16" + RETURN
        doc = artifact(branch(start, "00", read))
        [p] = doc["layouts"][0]["params"]
        assert p["candidate"] == expected and p["stride"] == 32
        assert all(t.startswith("evm.calldataload(") for t in excerpts(doc, p["lengthRead"]))


def check_witnesses():
    # The zero test returns a flag while SSTORE receives the raw word.
    doc = artifact(HEAD + "8015155f52805f5560205ff3")
    [p] = doc["layouts"][0]["params"]
    assert p["candidate"] == "unknown" and p["evidence"] == ["head", "nonzero"]
    zero, stored = p["uses"]
    assert all(" != 0)" in t for t in excerpts(doc, zero))
    assert all(t.startswith("evm.sstore(") for t in excerpts(doc, stored))
    [checked] = params(branch(HEAD + "8015158114", "5f5ffd", "805f55" + RETURN))
    assert checked["candidate"] == "bool" and "validated" in checked["evidence"]
    assert params(HEAD + "1515805f55" + RETURN)[0]["candidate"] == "bool"

    # The first order check alone would not distinguish the mapping key.
    # The later division is the actual supporting operand occurrence.
    key = HEAD + "805f52600360205260405f205490"
    doc = artifact(key + "8034105f520460205260405ff3")
    [p] = doc["layouts"][0]["params"]
    assert p["candidate"] == "uint256" and "byUse" in p["evidence"]
    assert all(" / " in t for t in excerpts(doc, p["uses"][1]))
    signed = HEAD + "8060051360405280"
    tail = "13602052155f5260605ff3"
    assert params(signed + "5f" + tail)[0]["candidate"] == "int256"
    assert params(signed + "6007" + tail)[0]["candidate"] == "unknown"


if __name__ == "__main__":
    check_padding()
    with tempfile.TemporaryDirectory() as folder:
        check_product(Path(folder) / "product.json")
    check_arms()
    check_witnesses()
    print("ABI padding, product, branch uses, array evidence and replay passed.")
