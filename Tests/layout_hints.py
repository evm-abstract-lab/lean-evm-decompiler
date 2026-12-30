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


def check_memory_dispatch(target):
    # Cover both text projections, the selected arm and replay. The Lean
    # store and load lemmas apply to any first word, including a padded one.
    load = "5f51"
    save = "5f35601c52"
    compare = "631234567814"
    fail = "5f5ffd"
    handler = "600435" + RETURN
    for test in (save + load, save + "5f602052" + load, save + load + "5f601f52"):
        source = branch(test + compare, fail, handler)
        packet = artifact(source)
        [entry] = packet["layouts"]
        assert entry["selector"] == "0x12345678"
        assert all("0x12345678" in text for text in excerpts(packet, entry))
        [param] = entry["params"]
        assert (param["word"], param["offset"]) == (0, 4)
        assert all("return" in text for text in excerpts(packet, entry["branch"]))
        assert verify(target, packet, source=source)["layouts"] == "replayed"
        entry["selector"] = "0x12345679"
        assert "layouts" in verify(target, packet, code=1, source=source)["mismatches"]

    # A stale word, unrelated calldata and untracked aliases must not
    # become dispatch evidence just by matching a four-byte constant.
    for prefix in (
        "60015f53" + save, "600435601c52", "5f35601d52",
        save + "5f601f52", save + "5f3452", save + "6001601f5f5f5f60045af150",
    ):
        packet = artifact(branch(prefix + load + compare, fail, handler))
        assert packet["formal"]["status"] == "certified" and packet["layouts"] == []

    # Exercise an actual multi-entry loop. The first comparison can
    # forward its already loaded word, or the next case can reload it.
    def dispatch(carry, write):
        r = LabeledRuntime()
        r.emit("6004361015")
        r.target("begin")
        r.emit("57")
        r.jump("other")
        r.label("begin")
        r.emit(save + (load if carry else ""))
        for i, key in enumerate([0x12345678, 0x87654321]):
            if i:
                r.label("second")
                r.emit(write)
            r.emit("80" if carry else load)
            r.push(key, 4)
            r.emit("1415")
            r.target("other" if i else "second")
            r.emit("5750" if carry else "57")
            r.push(4 + 32 * i, 1)
            r.emit("35")
            r.target("return")
            r.emit("610160526101605156")
        r.label("other")
        r.emit(fail)
        r.label("return")
        r.emit(RETURN + "5b00" * 33)
        return r.finish()

    for profile in ("evm64", "unrestricted"):
        for carry, shift in ((False, 32), (False, 31), (True, 31)):
            source = dispatch(carry, "5f" + push(shift) + "52")
            packet = artifact(source, profile)
            expected = ["0x12345678", "0x87654321"] if carry or shift == 32 else ["0x12345678"]
            assert [e["selector"] for e in packet["layouts"]] == expected
            for i, entry in enumerate(packet["layouts"]):
                [param] = entry["params"]
                assert param["word"] == i
                assert all(expected[i] in text for text in excerpts(packet, entry))
                assert all("calldataload" in text for text in excerpts(packet, entry["branch"]))
            assert verify(target, packet, source=source)["behavior"] == "certified"

    # The initialization may already compare a selector, before entering
    # the loop. In a later arm x1 can instead be an untouched size and a
    # shortened return (tag, head) writes only x2. Distinguish which of
    # these slots the shared handler stores, in both sets of coordinates.
    def menu(seed, store):
        r = LabeledRuntime()
        if not seed:
            r.emit("36")  # x1 = calldatasize
            r.jump("begin")
            r.label("begin")
        r.emit(save + load + compare + "15")
        r.target("other")
        r.emit("57600435")
        r.target("handler")
        r.emit("610160526101605156")
        r.label("other")
        r.target("reject")
        r.emit("610160526101605156")
        r.label("reject")
        r.emit("5f5f52" + fail)
        r.label("handler")
        r.emit(store + "5b00" * 33)
        return r.finish()

    for profile in ("evm64", "unrestricted"):
        for seed, store, register in ((True, "5f5500", 1), (False, "5f5500", 2),
                                      (False, "905f5500", None)):
            source = menu(seed, store)
            packet = artifact(source, profile)
            [entry] = packet["layouts"]
            assert entry["selector"] == "0x12345678"
            [param] = entry["params"]
            assert param["offset"] == 4
            if register is None:
                assert not param.get("uses")
                assert "evm.sstore(0, x1)" in packet["formal"]["reading"]
            else:
                [use] = param["uses"]
                assert use["role"] == "stored"
                assert all(f"evm.sstore(0, x{register})" in text for text in excerpts(packet, use))
            assert verify(target, packet, source=source)["layouts"] == "replayed"


def check_loop_inputs(target):
    # Keep the comparison outside the loop and the quotient on entry.
    # They have distinct paired ranges despite sharing an unsigned role.
    lookup = "805f52600260205260405f205450"
    source = HEAD + lookup + "80341061002d575f80fd5b5b600a90048061002e57" + RETURN
    for profile in ("evm64", "unrestricted"):
        doc = artifact(source, profile)
        [p] = doc["layouts"][0]["params"]
        assert p["candidate"] == "uint256" and p["bits"] is None and "byUse" in p["evidence"]
        key, earlier, first = p["uses"]
        assert key["role"] == "mappingKey"
        assert earlier["role"] == first["role"] == "unsigned"
        assert earlier["operation"] == ">=" and "loopInput" not in earlier
        assert list(excerpts(doc, earlier)) == [
            "(@gas(2, 3) evm.callvalue() >= @gas(3, 3, 10) x2)", "(evm.callvalue() >= x2)"]
        assert list(excerpts(doc, first["loopInput"])) == ["x2"] * 2
        assert list(excerpts(doc, first)) == ["(x7 / 10)"] * 2
        assert verify(target, doc, source=source)["behavior"] == "certified"
        first["loopInput"]["readingStart"] += 1
        verify(target, doc, code=1, source=source)

    # An order comparison plus a decrement supports an unsigned guess.
    # An unrelated initial value, a replaced operand or a second order
    # observation with no independent role must leave the type open.
    prefix = HEAD + "80341061001f575f80fd5b"
    [arg] = params(prefix + "5b600190038061002057" + RETURN)
    assert arg["candidate"] == "uint256" and "loopInput" in arg["uses"][-1]
    for loop in ("50345b600190038061002257", "5b5034600190038061002057", "5b600a90048061002057"):
        [arg] = params(prefix + loop + RETURN)
        assert arg["candidate"] == "unknown"
        assert all("loopInput" not in u for u in arg.get("uses", []))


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


def check_field_order(path):
    # The comparison proof permits operand exchange. The exported ABI
    # use must describe the actual outer operator at both byte ranges.
    for test, op, stale in (("10", "<=", ">="), ("1015", ">", "<"),
                            ("11", ">=", "<="), ("1115", "<", ">")):
        for swap, expected in (("", op), ("90", stale)):
            source = branch(HEAD + "4281" + swap + test, "5f5ffd", "5f5500")
            doc = artifact(source)
            [p] = doc["layouts"][0]["params"]
            assert p["candidate"] == "uint256" and "byUse" in p["evidence"]
            use, stored = p["uses"]
            assert (use["role"], use["operation"]) == ("unsigned", expected)
            assert (stored["role"], stored["operation"]) == ("stored", "evm.sstore")
            priced, reading = excerpts(doc, use)
            assert reading == f"(evm.timestamp() {expected} x2)"
            assert priced.startswith(f"(evm.timestamp() {expected} @gas(") and priced.endswith(" x2)")
            if not swap:
                assert verify(path, doc, source=source)["layouts"] == "replayed"
                use["operation"] = stale
                result = verify(path, doc, code=1, source=source)
                assert result["mismatches"] == ["layouts"] and result["behavior"] == "certified"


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


def check_zero_tests():
    # Only the real controlling comparison can explain a missing
    # x != 0. Pin both projections, including reversed predicates.
    for test, op, expected in (("5f10", ">=", "(0 >= x2)"),
                               ("5f9011", "<=", "(x2 <= 0)"),
                               ("60011115", ">", "(1 > x2)"),
                               ("6001901015", "<", "(x2 < 1)")):
        doc = artifact(branch(HEAD + "80" + test, "5f80fd", "5f5500"))
        [word] = doc["layouts"][0]["params"]
        [use] = [u for u in word["uses"] if u["role"] == "zero"]
        assert use["operation"] == op and list(excerpts(doc, use)) == [expected] * 2
    [wider] = params(branch(HEAD + "806002901015", "5f80fd", "5f5500"))
    assert all(u["role"] != "zero" for u in wider.get("uses", []))
    for flag in ("805f109004", "805f90119004", "8015159004"):
        [arg] = params(HEAD + flag + RETURN)
        assert arg["candidate"] == "unknown"
        assert all(u["role"] != "zero" for u in arg.get("uses", []))


def check_masked_operands(path):
    # A mask is a whole-word use only on a path that established its
    # identity. Exercise the native spans, including the case where a
    # wrong call would leave the total number of anchors unchanged.
    mask = "5f1960601c16"
    lookup = "5f52600360205260405f2054" + RETURN
    def uses(doc, which=0):
        return [list(excerpts(doc, u))
                for p in doc["layouts"][which]["params"] for u in p.get("uses", [])
                if (u["role"], u["operation"]) == ("mappingKey", "slot.mapping")]

    # CALLVALUE selects the root. The join reloads the key directly.
    # One path produces a diagnostic revert after loading the slot.
    for end in ("f3", "fd"):
        for predicate, word, bits in (("14", "04", "60"), ("18", "04", "60"),
                                      ("14", "24", "60"), ("14", "04", "68")):
            test = HEAD + "80" + mask + predicate
            body = f"5f34602c575060035b60{word}355f1960{bits}1c165f5260205260405f20545f5260205f{end}"
            code = branch(test, "5f80fd", body)
            doc = artifact(code)
            assert doc["formal"]["status"] == "certified"
            if predicate == "14" and word == "04" and bits == "60":
                assert uses(doc) == [["slot.mapping(x5, cast<address>(@use(x6)))",
                                      "slot.mapping(x5, cast<address>(abi.head(0)))"]]
                assert verify(path, doc, source=code)["ok"]
                [word0] = doc["layouts"][0]["params"]
                word0.pop("uses")
                assert verify(path, doc, 1, code)["mismatches"] == ["layouts"]
            else:
                assert uses(doc) == []
                if predicate == "18":
                    assert "validated" not in doc["layouts"][0]["params"][0]["evidence"]

    # The returning mismatch uses root 3. Only the equality continuation
    # at root 7 uses the entire word, either directly or under the mask.
    for swap, local in (("92", "x2"), ("91", "x3")):
        code = (HEAD + "80" + mask + "3458828414603e57600e01575f80fd5b" + lookup +
                "5b" + swap + "5f52600760205260405f2054" + RETURN)
        assert uses(artifact(code)) == [[f"slot.mapping(7, {local})"] * 2]

    # The first traversal updates the tuple. Both backedges reload a
    # head, but only the first preserves the initial checked source.
    for offset in ("04", "24"):
        code = (HEAD + "8080" + mask + "146024575f80fd5b5f5b346037576039575060" +
                offset + "3560016026565b005b" + mask + lookup)
        doc = artifact(code)
        assert "loop {" in doc["formal"]["reading"]
        assert uses(doc) == ([["slot.mapping(3, x9)"] * 2] if offset == "04" else [])
    # The backedge can replace a raw signed head by a completely
    # different low byte. No unsigned width evidence is needed to
    # expose this stale first-iteration alias.
    signed = HEAD + "808060000b146021575f80fd5b5f5b346037576039575060243560ff1660016023565b005b"
    doc = artifact(signed + lookup)
    assert "loop {" in doc["formal"]["reading"] and "slot.mapping" in doc["formal"]["reading"]
    assert not uses(doc)

    # An immediate exit bypasses the guard on the backedge.
    post = "5b600435" + mask + lookup
    late = ENTRY + "345b602e5760043580" + mask + "146028575f80fd5b6001601356" + post
    doc = artifact(late)
    assert "validated" not in doc["layouts"][0]["params"][0]["evidence"] and not uses(doc)
    early = HEAD + "80" + mask + "146023575f80fd5b345b602e576001602556" + post
    assert uses(artifact(early)) == [["slot.mapping(3, cast<address>(@use(x5)))",
                                     "slot.mapping(3, cast<address>(abi.head(0)))"]]

    # Split the lookup and the later equality check into shared regions.
    # Caller A guards too late. B checks the padding before the handoff.
    def shared(reload, guard):
        r = LabeledRuntime()
        emit, label, target, jump = r.emit, r.label, r.target, r.jump
        emit("5f3560e01c80631234567814")
        target("A")
        emit("57638765432114")
        target("B")
        emit("573334")
        jump("later")
        label("A")
        emit("50600435")
        if reload:
            emit("60011415")
            target("use")
            emit("575f80fd")
        else:
            jump("use")
        label("B")
        emit(("600435" if reload else "60243580") + "60a01c15")
        target("pass")
        emit("575f80fd")
        label("pass")
        jump("use")
        label("use")
        if reload:
            emit("600435")
        emit("80" + mask + "5f52603c60205260405f2054")
        jump("later")
        label("later")
        emit(guard + "80" + mask + "14")
        target("ok")
        emit("575f5260205ffd")
        label("ok")
        for i in range(10):
            emit(f"8060{i:02x}1a")
            target(i if i != 9 else "reject")
            emit("57")
            if i:
                label(i - 1)
        emit(RETURN)
        label("reject")
        emit("5f5260205ffd")
        return r.finish()

    for reload in (False, True):
        for guard in ("81", "80"):
            doc = artifact(shared(reload, guard))
            assert doc["formal"]["certificate"]["regions"]
            assert [l["selector"] for l in doc["layouts"]] == ["0x12345678", "0x87654321"]
            assert uses(doc) == []
            name = "x7" if reload else "x6"
            assert uses(doc, 1) == [[f"slot.mapping(60, {name})"] * 2]
            a, b = (l["params"][0] for l in doc["layouts"])
            assert ("validated" in a["evidence"]) == (guard == "81")
            assert "validated" in b["evidence"]


def check_shared_elements(path):
    # Four selectors bind the array data pointer in an immutable tuple.
    # The shared loop follows the binding. Only the negative control
    # replaces the pointer with a different head on the next iteration.
    def shared(changing):
        r = LabeledRuntime()
        emit, label, target, jump = r.emit, r.label, r.target, r.jump
        emit("5f3560e01c")
        for i in range(4):
            emit("80" + push(0x12000000 + i) + "14")
            target(i)
            emit("57")
        emit("5f80fd")
        for i in range(4):
            label(i)
            emit("50600435602435600401803560208201")
            # Check data + 64 * length against CALLDATASIZE.
            emit("8160400281013610")
            target("bad")
            emit("5780825f")
            jump("loop")
        label("bad")
        emit("5f80fd")
        label("loop")
        emit("81811015")
        target("done")
        emit("578060400283018035" + push(2**160 - 1) + "165f55")
        emit("60200135600155")
        if changing:
            emit("915060443560240191")
        emit("600101")
        jump("loop")
        label("done")
        emit("8660035500")
        return r.finish()

    for changing in (False, True):
        code = shared(changing)
        doc = artifact(code)
        assert doc["formal"]["reading"].count("continue") == 1
        assert {int(l["selector"], 16) for l in doc["layouts"]} == set(range(0x12000000, 0x12000004))
        for entry in doc["layouts"]:
            [p] = [x for x in entry["params"] if x["word"] == 1]
            assert p["stride"] == 64 and "bounds" in p["evidence"]
            if changing:
                assert not p.get("elementFields")
                continue
            first, second = p["elementFields"]
            assert (first["offset"], first["candidate"]) == (0, "address")
            assert (second["offset"], second["candidate"]) == (32, "unknown")
            assert all(t == "evm.calldataload(x13)" for t in excerpts(doc, first))
            assert all(t == "abi.field(x13, 1)" for t in excerpts(doc, second))
            assert first["start"] >= entry["branch"]["end"]
            assert second["readingStart"] >= entry["branch"]["readingEnd"]
        assert verify(path, doc, source=code)["layouts"] == "replayed"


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
    check_zero_tests()
    check_padding()
    with tempfile.TemporaryDirectory() as folder:
        check_memory_dispatch(Path(folder) / "dispatch.json")
        check_loop_inputs(Path(folder) / "loop.json")
        check_masked_operands(Path(folder) / "masked.json")
        check_shared_elements(Path(folder) / "shared.json")
        check_field_order(Path(folder) / "order.json")
        check_product(Path(folder) / "product.json")
        check_copy_origins(Path(folder) / "copies.json")
    check_arms()
    check_caller_uses()
    check_witnesses()
    print("ABI padding, products, copy origins, caller-specific uses and replay passed.")
