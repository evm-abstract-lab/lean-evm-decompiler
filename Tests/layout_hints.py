"""Native ABI hint tests for branch selection, both byte projections and replay.

The Lean theorems cover the comparison arithmetic and order-independent
array join. These inputs exercise the actual emitter and metadata lookup.
Run with python3 -B Tests/layout_hints.py after building decompile.
"""
from pathlib import Path
import tempfile

from formal_artifact import LabeledRuntime, artifact, verify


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


def check_removed_writes():
    # The AND can occur before or after a dead MSTORE8. On deletion,
    # its price and its width evidence must move to the same use.
    prefix = "5f3560e01c806312345678146012575f55005b60043561010081106021575f5ffd5b"
    for middle in ("5f5f5360ff16", "60ff165f5f53", "60ff16"):
        [word] = params(prefix + middle + RETURN)
        assert (word["candidate"], word["bits"]) == ("uint8", 8)
        assert "mask" in word["evidence"]
    [plain] = params(prefix + "5f5f53" + RETURN)
    assert plain["candidate"] == "unknown" and "mask" not in plain["evidence"]
    # The pre-read meter now lives on the left side of the account
    # comparison. The removed mask still belongs to the input word.
    [checked] = params(prefix + "60ff163b158015602f575f80fd5b505a5f5500")
    assert (checked["candidate"], checked["bits"]) == ("uint8", 8)
    assert "mask" in checked["evidence"]

    # Both multiplications use the same word. Only the second survives.
    # The ABI link must refer to that operation in both projections.
    doc = artifact(HEAD + "806007025f53600902" + RETURN)
    [layout] = doc["layouts"]
    [word] = layout["params"]
    assert word["candidate"] == "unknown"
    [use] = word["uses"]
    assert (use["role"], use["operation"]) == ("arithmetic", "*")
    assert list(excerpts(doc, use)) == ["(9 * @use(x2))", "(9 * abi.head(0))"]
    rows = doc["formal"]["certificate"]["rows"]
    [product] = [site for site in doc["mapping"]
                 if rows[site["step"]]["pc"] in (24, 29) and site["role"] == "value"]
    assert rows[product["step"]]["pc"] == 29
    for key in ("start", "end", "readingStart", "readingEnd"):
        assert use[key] == product[key]

    # Replacing x + 0 by x leaves a visible use of the value itself.
    # Only the later product is a witness of arithmetic in this text.
    doc = artifact(HEAD + "805f51015f55600902" + RETURN)
    [use] = doc["layouts"][0]["params"][0]["uses"]
    assert (use["role"], use["operation"]) == ("arithmetic", "*")
    assert all("9 * " in t for t in excerpts(doc, use))
    rows = doc["formal"]["certificate"]["rows"]
    [product] = [m for m in doc["mapping"] if rows[m["step"]]["pc"] == 29 and m["role"] == "value"]
    assert list(excerpts(doc, use)) == list(excerpts(doc, product))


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
    [separate] = params(branch(HEAD + "80" + mask + "5f5234", "00", "60401c" + mask + RETURN))
    assert separate["candidate"] == "unknown" and "conflict" in separate["evidence"]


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


def check_copy_origins(path):
    # The cursor is read from initially empty memory. CALLER overwrites
    # the first element through equivalent addresses or a byte write.
    copied = ENTRY + "6040516004356004018035602002906020018260200137"
    read = "60200151" + push(2**160 - 1) + "16"
    use = "80" + read + "5f55"
    write = "33816021016001900352"
    stores = ("338160200152", "33602052", write, "3381602001191952", "338160200153")
    for store in stores:
        [p] = params(branch(copied + store + "34", use, "00"))
        assert p["candidate"] == "unknown[]" and p["stride"] == 32
        assert p["evidence"] == ["head", "base", "length", "copy"]
    [clean] = params(branch(copied + "34", use, "00"))
    assert clean["candidate"] == "address[]" and "index" in clean["evidence"]
    for effect, expected in ((write, "unknown[]"), (write + "00", "address[]")):
        [p] = params(branch(copied + "34", effect, "") + read + RETURN)
        assert p["candidate"] == expected

    # Each cursor is loaded separately and advanced by a different
    # parameter's length. Check each guard separately and a later alias.
    def length(code, index, capped):
        code += push(4 + index * 32) + "356004018035"
        if capped:
            code = branch(code + "80" + push(256) + "1015", "5f5ffd", "")
        return code

    advance = "816020026020018101604052"
    payload = "9160200190602002908260200137"

    def array(code, index, capped):
        return length(code, index, capped) + "604051" + advance + "818152" + payload

    start = branch("60806040525f3560e01c631234567814", "5f5ffd", "")
    # A full word written at p+32+32*MLOAD(p) follows a word array.
    # MLOAD(p+32*i) may be element zero instead, including when a
    # runtime length of one and that element's value of zero disagree.
    base = array(start, 0, True)
    def visible_store(code, expected):
        # Observe a side effect before reading. Otherwise the optimizer
        # can inline the store into the slice and skip inventory lookup.
        for profile in ("evm64", "unrestricted"):
            doc = artifact(code + "345f55" + read + RETURN, profile)
            p = doc["layouts"][0]["params"][-1]
            assert p["candidate"] == expected and p["stride"] == 32
            assert "ifLengthsFit64" not in p and "paidCopy" not in p["evidence"]

    for index, expected in (("5f", "address[]"), ("34", "unknown[]")):
        visible_store(base + index + "6020028101516020026020018101339052", expected)

    # An extra 32-byte allocation puts the next header at p+64+32*n.
    # Store through p after writing that header, but before advancing
    # the cursor. Either one-byte overlap invalidates its size witness.
    fixed = length(base + "604051602001604052", 1, True) + "604051818152"
    for displacement in (32, 33, 64, 95, 96):
        write_at = "5f60043560040135602002" + push(displacement) + "01850152"
        code = fixed + write_at + advance + payload + "80516020026020018101339052"
        visible_store(code, "address[]" if displacement in (32, 96) else "unknown[]")

    for first, second, effect, expected in (
        (True, True, "", "address[]"), (False, True, "", "unknown[]"),
        (True, False, "", "unknown[]"), (True, True, write, "unknown[]"),
        (False, False, "", "unknown[]"), (False, False, write, "unknown[]"),
        # STATICCALL output at scratch, at a fresh cursor, or on the
        # first payload. Even a shorter reply could overwrite it.
        (True, True, "602060205f5f5f5afa50", "address[]"),
        (True, True, "60206040515f5f5f5afa50", "address[]"),
        (True, True, "6020816020015f5f5f5afa50", "unknown[]"),
    ):
        data = array(array(start, 0, first), 1, second)
        src = data + "50" + effect + read + RETURN
        # Keep unrestricted behavior independent of entry gas. In
        # evm64 the exact paid copy can also justify separation.
        doc = artifact(src, "unrestricted")
        a, b = doc["layouts"][0]["params"]
        assert a["candidate"] == expected and b["candidate"] == "unknown[]"
        assert all("copy" in arg["evidence"] and arg["stride"] == 32 for arg in (a, b))
        assert "ifLengthsFit64" not in b
        limited = artifact(src)
        paid, other = limited["layouts"][0]["params"]
        assert other["candidate"] == "unknown[]" and "paidCopy" not in other["evidence"]
        if effect or first and second:
            assert "ifLengthsFit64" not in a
            assert paid["candidate"] == expected and "paidCopy" not in paid["evidence"]
        else:
            assert "paidCopy" not in a["evidence"]
            assert paid["candidate"] == "address[]" and "paidCopy" in paid["evidence"]
            assert "validated" not in paid["evidence"] and "ifLengthsFit64" not in paid
            assert a["ifLengthsFit64"] == {"candidate": "address[]", "words": [0, 1]}
            assert a["bits"] is None and "mask" not in a["evidence"]
            if not first and not second:
                assert verify(path, limited, source=src)["layouts"] == "replayed"
                paid["evidence"].remove("paidCopy")
                assert verify(path, limited, 1, src)["mismatches"] == ["layouts"]
                assert verify(path, doc, source=src)["layouts"] == "replayed"
                a["ifLengthsFit64"]["words"].pop()
                assert verify(path, doc, 1, src)["mismatches"] == ["layouts"]


def check_caller_uses():
    # Two callers preserve the same slots through seven nested calls.
    # Only one return site compares and multiplies the carried word.
    # Swap the return labels to distinguish the input from the literal.
    def program(matched, split=None):
        r = LabeledRuntime()
        emit, label, target, jump = r.emit, r.label, r.target, r.jump
        emit("5f3560e01c63a101beef14")
        target("head")
        emit("57" if split else "576020")
        target("pop" if matched else "use")
        jump(0)
        label("head")
        emit("600435")
        if split:
            emit("5f525f602435" + split)
            target("signed")
            emit("5760205ff3")
            label("signed")
        target("use" if matched else "pop")
        jump(0)
        label("pop")
        emit("00" if split else "5000")
        label("use")
        emit("600435803411900360205260405ff3" if split else "8036109060070201" + RETURN)
        for level in range(7):
            label(level)
            start = 100 if split else 36
            emit(f"61{start + level * 32:04x}35")
            target(("alt", level))
            emit("57")
            for side in (0, 1):
                if side:
                    label(("alt", level))
                target((level, side))
                jump(level + 1)
                label((level, side))
                emit("56")
        label(7)
        emit("345f18")
        for i in range(19):
            emit(f"61{384 + i * 32:04x}3518")
        emit("60405256" if split else "5f5256")
        return r.finish()

    for matched in (False, True):
        doc = artifact(program(matched))
        assert doc["formal"]["status"] == "certified"
        [p] = doc["layouts"][0]["params"]
        assert all(t == "abi.head(0)" for t in excerpts(doc, p))
        if matched:
            assert p["candidate"] == "uint256" and "byUse" in p["evidence"]
            assert {(u["operation"], u["role"]) for u in p["uses"]} == {
                ("<", "unsigned"), ("*", "arithmetic")}
            for u in p["uses"]:
                assert all(u["operation"] in t for t in excerpts(doc, u))
        else:
            assert p["candidate"] == "unknown" and not p.get("uses")

    # Transfer only the return label, then reload the packed word in
    # the shared region. An intervening signed test still guards both uses.
    for split, expected in (("13", "unknown"), ("11", "uint256")):
        doc = artifact(program(True, split))
        assert doc["formal"]["certificate"]["regions"]
        p = doc["layouts"][0]["params"][0]
        assert p["candidate"] == expected
        assert {u["role"] for u in p["uses"]} == {"unsigned", "arithmetic"}


def check_witnesses():
    # Both + and - precede the fold. The surviving use must name the
    # actual operator, including when the displacement changes sign.
    for inner, outer, op in (("600101", "60029003", "-"), ("60019003", "600201", "+")):
        doc = artifact(HEAD + "8034105f55" + inner + outer + RETURN)
        [p] = doc["layouts"][0]["params"]
        assert p["candidate"] == "uint256"
        [arith] = [u for u in p["uses"] if u["role"] == "arithmetic"]
        assert arith["operation"] == op
        expected = "(x2 - 1)" if op == "-" else "(1 + x2)"
        assert list(excerpts(doc, arith)) == [expected, expected]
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
    check_removed_writes()
    check_padding()
    with tempfile.TemporaryDirectory() as folder:
        check_product(Path(folder) / "product.json")
        check_copy_origins(Path(folder) / "copies.json")
    check_arms()
    check_caller_uses()
    check_witnesses()
    print("ABI padding, products, copy origins, caller-specific uses and replay passed.")
