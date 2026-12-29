"""Compare exact LOG windows, charges and event order on synthetic messages.

Build with lake build decompile log_replay and run with Python 3.12 and
ethereum-execution==2.20.0. The native checker runs the source under
Lean Osaka and the two saved documents under the fixed language. The
independent interpreter runs the bytecode under EELS Osaka. The schedule
starts with message gas and excludes the intrinsic cost of a transaction.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import platform
import re
import subprocess
import tempfile
from collections import Counter, defaultdict
from dataclasses import dataclass
from importlib.metadata import version
from pathlib import Path

from ethereum.forks.osaka.fork_types import Account, Address
from ethereum.forks.osaka.state import State, TransientStorage, get_account, set_account
from ethereum.forks.osaka.vm import BlockEnvironment, Message, TransactionEnvironment
from ethereum.forks.osaka.vm.exceptions import OutOfGasError, Revert, WriteInStaticContext
from ethereum.forks.osaka.vm.interpreter import process_message_call
from ethereum.trace import OpException, OpStart, TransactionEnd, set_evm_trace
from ethereum_types.bytes import Bytes32
from ethereum_types.numeric import U64, U256, Uint

ROOT = Path(__file__).resolve().parents[1]
BINS = ROOT / ".lake/build/bin"
PROFILES = ("evm64", "unrestricted")
MAX = (1 << 256) - 1
ORIGIN = Address((77).to_bytes(20, "big"))
ZERO = Bytes32(bytes(32))
EMITTER = int("abcde0000000000000000000000000000000def1", 16)
CODE = 90


@dataclass(frozen=True)
class Context:
    tag: str
    owner: int
    code_addr: int
    value: int
    static: bool
    data: bytes


def logs(series):
    return tuple(
        (entry.address.hex(), tuple(t.hex() for t in entry.topics), entry.data.hex()) for entry in series
    )


def eels(src, ctx, gas):
    owner = Address(ctx.owner.to_bytes(20, "big"))
    code_addr = Address(ctx.code_addr.to_bytes(20, "big"))
    state = State()
    for address, program in ((ORIGIN, b""), (owner, b""), (code_addr, src)):
        set_account(state, address, Account(Uint(0), U256(MAX), program))
    block = BlockEnvironment(
        U64(1),
        state,
        Uint(30_000_000),
        [],
        Address(bytes(20)),
        Uint(1),
        Uint(1),
        U256(0),
        ZERO,
        U64(0),
        ZERO,
    )
    tx = TransactionEnvironment(
        ORIGIN, Uint(0), Uint(gas), set(), set(), TransientStorage(), (), (), None, None
    )
    message = Message(
        block_env=block,
        tx_env=tx,
        caller=ORIGIN,
        target=owner,
        current_target=owner,
        gas=Uint(gas),
        value=U256(ctx.value),
        data=ctx.data,
        code_address=code_addr,
        code=src,
        depth=Uint(0),
        should_transfer_value=False,
        is_static=ctx.static,
        accessed_addresses={owner, code_addr},
        accessed_storage_keys=set(),
        disable_precompiles=False,
        parent_evm=None,
    )
    steps = []
    fault = None
    ended = None

    def trace(frame, event):
        nonlocal fault, ended
        if isinstance(event, OpStart):
            pc = int(frame.pc)
            assert frame.message.depth == 0 and src[pc] == event.op.value and len(frame.memory) % 32 == 0
            steps.append((pc, int(frame.gas_left), len(frame.memory) // 32, len(frame.logs)))
        elif isinstance(event, OpException):
            assert fault is None
            fault = (int(frame.pc), int(frame.gas_left), len(frame.memory) // 32, logs(frame.logs))
        elif isinstance(event, TransactionEnd):
            assert ended is None
            ended = (int(frame.pc), int(frame.gas_left), len(frame.memory) // 32, logs(frame.logs))

    previous = set_evm_trace(trace)
    try:
        result = process_message_call(message)
    finally:
        set_evm_trace(previous)
    assert ended is not None and steps
    end_pc, balance, words, history = ended
    assert balance == int(result.gas_left)
    assert result.refund_counter == 0 and not result.accounts_to_delete
    for address in {ORIGIN, owner, code_addr}:
        account = get_account(state, address)
        assert int(account.balance) == MAX and int(account.nonce) == 0
        assert account.code == (src if address == code_addr else b"")
    if isinstance(result.error, OutOfGasError):
        kind = "oog"
    elif isinstance(result.error, WriteInStaticContext):
        kind = "static"
    elif isinstance(result.error, Revert):
        kind = "revert"
    else:
        assert result.error is None, repr(result.error)
        kind = {0x00: "stop", 0xF3: "return"}[src[steps[-1][0]]]
    assert (result.error is None) == (fault is None)
    if fault is not None:
        assert fault[0] == end_pc and fault[2:] == ended[2:]
    return dict(
        kind=kind,
        pc=end_pc,
        balance=balance,
        words=words,
        output=bytes(result.return_data).hex(),
        history=history,
        committed=logs(result.logs),
        faultGas=fault and fault[1],
        starts=tuple(steps),
    )


@dataclass(frozen=True)
class Window:
    width: int
    offset: int
    arity: int
    callvalue: bool = False
    shift: int = 0
    length: int | None = None

    @property
    def span(self):
        return self.width if self.length is None else self.length


@dataclass(frozen=True)
class Case:
    name: str
    category: str
    windows: tuple[Window, ...]
    ending: str = "stop"


def programs():
    for width in (1, 32):
        for n in range(5):
            # The two final window starts straddle the first quadratic
            # memory surcharge at 22 and 23 active words.
            for pos in (0, 31, 32, 33, 8191, 704 - width, 705 - width):
                w = Window(width, pos, n)
                yield Case(f"load{width}_p{pos}_t{n}", "direct", (w,))
            yield Case(f"value{width}_p97_t{n}", "direct", (Window(width, 97, n, True),))
    # These retain the earlier image and pass the last event its own
    # exact packed field. A failure after an emitted log must roll it back.
    pair = (Window(1, 0, 1), Window(32, 31, 4))
    for ending in ("stop", "tail", "revert", "return"):
        yield Case("pair_" + ending, "mixed", pair, ending)
    many = (Window(32, 33, 4), Window(1, 33, 0), Window(32, 0, 2))
    for ending in ("stop", "revert"):
        yield Case("three_" + ending, "mixed", many, ending)
    # Negative controls. The same byte count at a shifted start is a
    # different window. A zero-length read must not expand memory.
    yield Case("shifted", "control", (Window(32, 0, 3, shift=1),))
    yield Case("extended", "control", (Window(32, 32, 1, length=33),))
    yield Case("empty", "control", (Window(1, 0, 0, shift=4096, length=0),))
    yield Case("msize", "control", (Window(1, 704, 2),), "size")
    yield Case("revert_data", "direct", (Window(32, 97, 4),), "reason")
    yield Case("return_data", "direct", (Window(1, 97, 3),), "data")


def word(n):
    return n.to_bytes(32, "big")


def contexts():
    # The first call uses the contract's own code. The next message
    # has a distinct context and code address, supplied directly.
    def payload(seed):
        values = []
        for j in range(3):
            if seed:
                values += [MAX - (j * 0x101 + 0x55), 9 + j, 10 + j, 9 + j, 11 + j]
            else:
                values += [
                    int.from_bytes(bytes(range(j, j + 32)), "big"),
                    0,
                    1 << (255 - j),
                    (1 << 160) + j + 7,
                    MAX - j,
                ]
        return b"".join(map(word, values))

    return (
        Context("full", CODE, CODE, MAX - 0x55, False, payload(False)),
        Context("static", EMITTER, CODE, 0, True, payload(False)),
        Context("borrowed", EMITTER, CODE, 0x0100, False, payload(True)),
        Context("empty", EMITTER, EMITTER, 0, False, b""),
        Context("short", CODE, CODE, 0x1234, False, b"\xff\x80\0\x09\xa5\x7f\xee"),
    )


@dataclass(frozen=True)
class Step:
    pc: int
    op: int
    width: int
    cost_before: int
    base: int
    expansion: int
    log_data: int
    words_before: int
    words_after: int
    emitted_before: int

    @property
    def after(self):
        return self.cost_before + self.base + self.expansion + self.log_data


def cost(words):
    return 3 * words + words**2 // 512


def generate(case):
    """Build the fixtures, recording the component prices independently."""
    code = bytearray()
    steps = []
    active = spent = emitted = 0

    def add(op, base, p=0, n=0, *, extra=0, imm=b""):
        nonlocal active, spent, emitted
        high = max(active, (p + n + 31) // 32) if n else active
        steps.append(
            Step(
                len(code),
                op,
                1 + len(imm),
                spent,
                base,
                cost(high) - cost(active),
                extra,
                active,
                high,
                emitted,
            )
        )
        code.append(op)
        code.extend(imm)
        spent, active = steps[-1].after, high
        emitted += int(0xA0 <= op <= 0xA4)

    def push(x):
        n = (x.bit_length() + 7) // 8
        add(0x5F + n, 3 if n else 2, imm=x.to_bytes(n, "big"))

    def load(index):
        push(32 * index)
        add(0x35, 3)

    for j, w in enumerate(case.windows):
        if w.callvalue:
            add(0x34, 2)
        else:
            for i in reversed(range(1, w.arity + 1)):
                load(j * 5 + i)
            load(j * 5)
        push(w.offset)
        add(0x52 if w.width == 32 else 0x53, 3, w.offset, w.width)
        if w.callvalue:
            for i in range(w.arity, 0, -1):
                push(i)
        push(w.span)
        push(w.offset + w.shift)
        add(0xA0 + w.arity, 375 * (w.arity + 1), w.offset + w.shift, w.span, extra=8 * w.span)
    if case.ending == "tail":
        push(0x132)
        add(0x50, 2)
    if case.ending in ("stop", "tail"):
        add(0x00, 0)
    elif case.ending in ("return", "revert"):
        push(0)
        push(0)
        add(0xF3 if case.ending == "return" else 0xFD, 0)
    elif case.ending == "size":
        add(0x59, 2)
        push(0)
        add(0x52, 3, 0, 32)
        push(32)
        push(0)
        add(0xF3, 0, 0, 32)
    else:
        assert case.ending in ("reason", "data")
        push(0xCAFE)
        push(0)
        add(0x52, 3, 0, 32)
        push(2)
        push(30)
        add(0xFD if case.ending == "reason" else 0xF3, 0, 30, 2)
    return bytes(code), steps


def payloads(case, ctx):
    """Compute expected address, ordered topics and payload from fixture inputs."""
    image = bytearray()
    events = []

    def load(i):
        return ctx.data[32 * i : 32 * (i + 1)].ljust(32, b"\0")

    for j, w in enumerate(case.windows):
        p = w.offset + w.shift
        end = max(w.offset + w.width, p + w.span if w.span else 0)
        if end > len(image):
            image.extend(bytes(end - len(image)))
        data = word(ctx.value) if w.callvalue else load(j * 5)
        image[w.offset : w.offset + w.width] = data[-w.width :]
        topics = tuple(
            (word(i) if w.callvalue else load(j * 5 + i)).hex() for i in range(1, w.arity + 1)
        )
        events.append((ctx.owner.to_bytes(20, "big").hex(), topics, image[p : p + w.span].hex()))
    return tuple(events)


def gas_points(steps, full):
    if full:
        return range(steps[-1].after + 3)
    values = {0, steps[-1].after + 2}
    for s in steps:
        for edge in (s.cost_before, s.cost_before + s.base, s.after - s.log_data, s.after):
            values.update(x for x in (edge - 1, edge, edge + 1) if x >= 0)
    return sorted(values)


def intervals(values):
    result = []
    for v in values:
        if result and v == result[-1][1] + 1:
            result[-1][1] = v
        else:
            result.append([v, v])
    return result


def digest(body):
    return hashlib.sha256(body).hexdigest()


def inspect_packet(case, src, steps, packet, profile):
    assert packet["source"] == packet["hir"]["source"] == "0x" + src.hex()
    formal = packet["formal"]
    assert formal["status"] == "certified", (case.name, formal.get("reason"))
    cert = formal["certificate"]
    assert cert["source"] == packet["source"] and cert["profile"] == profile and cert["fork"] == "Osaka"
    assert cert["kind"] == "structured"
    rows = cert["rows"]
    assert rows == [dict(pc=s.pc, width=s.width, opcode=s.op, gas=s.base) for s in steps], case.name
    bodies = [formal[k].encode() for k in ("text", "reading")]
    assert bodies[0].startswith(f"evm-lang osaka message {profile}\n".encode())
    links = {(x["step"], x["role"]): x for x in packet["mapping"]}
    assert len(links) == len(packet["mapping"]) and {i for i, _ in links} == set(range(len(rows)))
    for (i, _), m in links.items():
        assert 0 <= m["start"] < m["end"] <= len(bodies[0])
        assert 0 <= m["readingStart"] < m["readingEnd"] <= len(bodies[1])
        assert any(o["pc"] == o["hirIndex"] == steps[i].pc for o in m["origins"])
    direct = int(case.category != "control")
    expected = [("emit", w.arity) for w in case.windows]
    if direct:
        expected[-1] = ("log", case.windows[-1].arity)
    for body in bodies:
        calls = [(kind.decode(), int(n)) for kind, n in re.findall(rb"evm\.(log|emit)([0-4])\(", body)]
        assert calls == expected, (case.name, profile, calls, expected)
    if case.category == "direct":
        assert b"buffer" not in bodies[1] and b"overlay(" not in bodies[1]
    if direct:
        w = case.windows[-1]
        event = max(i for i, s in enumerate(steps) if 0xA0 <= s.op <= 0xA4)
        writer = max(i for i, s in enumerate(steps) if s.op in (0x52, 0x53) and i < event)
        field, fee, action = links[writer, "value"], links[writer, "resource"], links[event, "statement"]
        assert (field["origins"][0]["kind"], field["precision"]) == ("word-writer", "conservative")
        assert fee["precision"] == action["precision"] == "direct"
        assert fee["origins"][0]["kind"] == "gas-checkpoint"
        assert bodies[0][fee["start"] : fee["end"]] == f"memory(3, {w.offset}, {w.width}, 0)".encode()
        for body, start, end in zip(bodies, ("start", "readingStart"), ("end", "readingEnd")):
            packed = body[field[start] : field[end]]
            assert packed.startswith(f"pack_bytes<uint{8 * w.width}>(".encode())
            assert body[action[start] : action[end]].startswith(f"evm.log{w.arity}(".encode() + packed)
    return bodies


def export(cli, root, case):
    src, steps = generate(case)
    (root / (case.name + ".hex")).write_text(src.hex() + "\n")
    records = {}
    for profile in PROFILES:
        path = root / f"{case.name}.{profile}.evm"
        flags = ["--reading-context", profile, src.hex()]
        raw = subprocess.check_output([cli, "--artifact", *flags])
        packet = json.loads(raw)
        text, reading = inspect_packet(case, src, steps, packet, profile)
        emitted = subprocess.check_output([cli, "--formal", *flags])
        assert emitted == text
        path.write_bytes(emitted)
        verified = subprocess.check_output([cli, "verify-text", path, "--source", src.hex()])
        assert verified.startswith(b"verified:")
        artifact = path.with_suffix(".json")
        artifact.write_bytes(raw)
        exact = subprocess.check_output(
            [cli, "verify-exact", artifact, "--source", src.hex(), "--reading-context", profile]
        )
        assert exact == f"verified: exact artifact ({profile}, certified)\n".encode()
        artifact.unlink()
        body = text.split(b"\n", 1)[1]
        if profile == PROFILES[0]:
            first = body, reading
        else:
            assert first == (body, reading)
        records[profile] = dict(formal=digest(text), reading=digest(reading), packet=digest(raw))
    return dict(source=src.hex(), keccak=packet["sourceKeccak256"], sha256=records)


def prepare(cli, root, cases):
    manifest = {case.name: export(cli, root, case) for case in cases}
    with cli.open("rb") as binary:
        return dict(cliSHA256=hashlib.file_digest(binary, "sha256").hexdigest(), programs=manifest)


def write_schedule(root, cases):
    schedule = root / "schedule.tsv"
    with schedule.open("w") as output:
        for case in cases:
            _, steps = generate(case)
            for ctx in contexts():
                points = gas_points(steps, ctx.tag in ("full", "static"))
                plan = ",".join(f"{low}-{high}" for low, high in intervals(points))
                print(
                    case.name,
                    ctx.tag,
                    ctx.owner,
                    ctx.code_addr,
                    ctx.value,
                    int(ctx.static),
                    ctx.data.hex(),
                    plan,
                    sep="\t",
                    file=output,
                )
    return schedule


def unpack(raw):
    entries = []
    if raw:
        for part in raw.split(";"):
            address, topics, data = part.split(":")
            entries.append((address, tuple(topics.split(",")) if topics else (), data))
    return tuple(entries)


def log_points(row):
    if not row["logPoints"]:
        return ()
    return tuple(tuple(map(int, x.split(":"))) for x in row["logPoints"].split(";"))


def planned(case, ctx, gas, steps):
    """A synthetic fixture's cost ledger, separate from all three engines."""
    prefix = []
    for s in steps:
        before = gas - s.cost_before
        assert before >= 0
        prefix.append((s.pc, before, s.words_before, s.emitted_before))
        is_log = 0xA0 <= s.op <= 0xA4
        # Lean charges the base before the static guard. EELS quotes
        # the entire LOG before that guard. Preserve both real reasons.
        if is_log and ctx.static and before >= s.base:
            return s, tuple(prefix), "static", ("oog" if gas < s.after else "static")
        if gas < s.after:
            return s, tuple(prefix), "oog", "oog"
    end = {
        "stop": "stop",
        "tail": "stop",
        "return": "return",
        "size": "return",
        "revert": "revert",
        "data": "return",
        "reason": "revert",
    }[case.ending]
    return s, tuple(prefix), end, end


def compare(case, ctx, gas, steps, expected_logs, row, frame):
    terminal, prefix, lean_kind, eels_kind = planned(case, ctx, gas, steps)
    starts = tuple(tuple(map(int, part.split(":"))) for part in row["starts"].split(";"))
    assert starts == frame["starts"] == prefix, ("instruction starts", starts, frame["starts"], prefix)
    assert (row["program"], row["input"], int(row["gas"])) == (case.name, ctx.tag, gas)
    assert row["outcome"] == lean_kind and frame["kind"] == eels_kind
    # Compare the actual executing PC. EELS additionally increments
    # its cursor on STOP. Keep that terminal representation separate.
    assert int(row["pc"]) == terminal.pc
    assert frame["pc"] == terminal.pc + int(eels_kind == "stop")
    failed = lean_kind in ("oog", "static")
    before = prefix[-1][1]
    left = gas - terminal.after
    assert int(row["left"]) == (before if failed else left)
    assert frame["balance"] == (0 if failed else left)
    if failed or lean_kind == "revert":
        assert frame["faultGas"] == (before if eels_kind == "oog" else left)
    else:
        assert frame["faultGas"] is None
    words = terminal.words_before if failed else terminal.words_after
    eels_words = terminal.words_before if eels_kind == "oog" else terminal.words_after
    assert int(row["words"]) == words and frame["words"] == eels_words
    returned = b""
    if not failed:
        if case.ending == "size":
            returned = word(32 * terminal.words_before)
        elif case.ending in ("reason", "data"):
            returned = bytes.fromhex("cafe")
    assert row["output"] == frame["output"] == returned.hex()
    history = expected_logs[: terminal.emitted_before]
    committed = history if lean_kind in ("stop", "return") else ()
    assert unpack(row["rawLogs"]) == frame["history"] == history
    assert unpack(row["committedLogs"]) == frame["committed"] == committed
    # The Lean checker compares both languages at the actual LOG boundary.
    # Reconstruct the same points from consecutive EELS OpStart events.
    # For a failing LOG, the retained source ledger is the pre-op ledger.
    charges = []
    for i, (pc, g, w, n) in enumerate(starts):
        op = steps[i].op
        assert pc == steps[i].pc
        if 0xA0 <= op <= 0xA4:
            if i + 1 < len(starts):
                _, next_g, next_w, next_n = frame["starts"][i + 1]
                assert next_n == n + 1
            else:
                assert failed
                next_g, next_w, next_n = g, w, n
            charges.append((op - 0xA0, g, next_g, w, next_w, n, next_n))
    assert log_points(row) == tuple(charges)


def sample(case, ctx, gas, steps):
    if case.name == "value32_p97_t0":
        return ctx.tag in ("full", "static") and gas in (403, 404, 659, 660, 661)
    end = steps[-1].after
    if case.name == "load1_p31_t4":
        return ctx.tag in ("full", "borrowed", "static") and gas in (end - 1, end)
    if case.name in ("extended", "shifted", "empty"):
        return ctx.tag in ("full", "static") and gas in (end - 1, end)
    if case.name in (
        "pair_tail",
        "pair_return",
        "pair_revert",
        "three_stop",
        "three_revert",
        "revert_data",
        "return_data",
        "msize",
        "load32_p673_t3",
    ):
        return ctx.tag in ("full", "borrowed") and gas in (end - 1, end)
    return False


def record(stats, row, frame):
    before = frame["starts"][-1][1]
    history, committed = frame["history"], frame["committed"]
    stats["messages"] += 1
    stats["physicalStarts"] += len(frame["starts"])
    stats["logInstructionsReached"] += int(bool(row["logPoints"])) + row["logPoints"].count(";")
    stats["logsBeforeExit"] += len(history)
    stats["logsCommitted"] += len(committed)
    stats["logsDiscarded"] += len(history) - len(committed)
    stats["messagesWithOrderedMultiLogs"] += int(len(history) > 1)
    stats["messagesWithDiscardedLogs"] += int(len(history) > len(committed))
    stats["outcomeDifference"] += int(frame["kind"] != row["outcome"])
    stats["finalGasDifference"] += int(frame["balance"] != int(row["left"]))
    stats["preResetGasDifference"] += int(
        frame["faultGas"] is not None and frame["faultGas"] != int(row["left"])
    )
    stats["terminalWordDifference"] += int(frame["words"] != int(row["words"]))
    stats["postStopCursorDifference"] += int(frame["pc"] != int(row["pc"]))
    if row["outcome"] in ("oog", "static"):
        stats["exceptional"] += 1
        stats["retainedNonzeroAtException"] += int(before != 0)


def evidence(row, frame):
    return {
        "program": row["program"],
        "input": row["input"],
        "gas": int(row["gas"]),
        "lastStart": frame["starts"][-1],
        "leanLogPoints": log_points(row),
        "lean": {
            "kind": row["outcome"],
            "pc": int(row["pc"]),
            "gas": int(row["left"]),
            "words": int(row["words"]),
        },
        "eels": {
            "kind": frame["kind"],
            "pc": frame["pc"],
            "gas": frame["balance"],
            "words": frame["words"],
            "gasAtOpException": frame["faultGas"],
        },
        "output": frame["output"],
        "logsBeforeExit": frame["history"],
        "committedLogs": frame["committed"],
    }


def replay(exe, root, cases, exports):
    schedule = write_schedule(root, cases)
    counts = Counter()
    by_pair = defaultdict(Counter)
    by_group = defaultdict(Counter)
    matrix = []
    witnesses = []
    with subprocess.Popen(
        [exe, root, schedule], stdout=subprocess.PIPE, text=True, encoding="ascii"
    ) as proc:
        rows = csv.DictReader(proc.stdout, delimiter="\t")
        try:
            for case in cases:
                src, steps = generate(case)
                aggregate = Counter()
                static_gaps = []
                memory_gaps = []
                stream = hashlib.sha256()
                row_count = 0
                for ctx in contexts():
                    full = ctx.tag in ("full", "static")
                    expected_logs = payloads(case, ctx)
                    points = gas_points(steps, full)
                    counts["fullSweep" if full else "boundarySweep"] += len(points)
                    for gas in points:
                        row = next(rows)
                        frame = eels(src, ctx, gas)
                        try:
                            compare(case, ctx, gas, steps, expected_logs, row, frame)
                        except AssertionError:
                            print(
                                json.dumps(
                                    {
                                        "name": case.name,
                                        "input": ctx.tag,
                                        "gas": gas,
                                        "lean": row,
                                        "eels": frame,
                                    }
                                ),
                                flush=True,
                            )
                            raise
                        row_count += 1
                        pair = row["outcome"] + "/" + frame["kind"]
                        aggregate[pair] += 1
                        record(counts, row, frame)
                        record(by_pair[pair], row, frame)
                        record(by_group[case.category], row, frame)
                        if row["outcome"] != frame["kind"]:
                            assert ctx.static and pair == "static/oog"
                            static_gaps.append(gas)
                        if int(row["words"]) != frame["words"]:
                            assert ctx.static and pair == "static/static"
                            memory_gaps.append(gas)
                        if sample(case, ctx, gas, steps):
                            witnesses.append(evidence(row, frame))
                        stream.update(
                            (
                                json.dumps(
                                    [list(row.values()), frame], sort_keys=True, separators=(",", ":")
                                )
                                + "\n"
                            ).encode()
                        )
                first_log = next(s for s in steps if 0xA0 <= s.op <= 0xA4)
                assert static_gaps == list(
                    range(first_log.cost_before + first_log.base, first_log.after)
                )
                assert bool(memory_gaps) == bool(first_log.expansion)
                matrix.append(
                    dict(
                        name=case.name,
                        category=case.category,
                        ending=case.ending,
                        **exports["programs"][case.name],
                        messages=row_count,
                        counts=aggregate,
                        terminalGas=steps[-1].after,
                        firstLogPC=first_log.pc,
                        firstLogEntryCost=first_log.cost_before,
                        firstLogBase=first_log.base,
                        firstLogExpansion=first_log.expansion,
                        firstLogData=first_log.log_data,
                        staticCauseDifferences=intervals(static_gaps),
                        staticWordDifferences=intervals(memory_gaps),
                        crossTraceSHA256=stream.hexdigest(),
                    )
                )
                print(case.name, row_count, dict(aggregate), flush=True)
            assert next(rows, None) is None
            assert proc.wait() == 0
        except BaseException:
            if proc.poll() is None:
                proc.kill()
            raise
    counts["leanDocumentExecutions"] = len(PROFILES) * counts["messages"]
    counts["programs"] = len(cases)
    counts["verifiedDocuments"] = len(PROFILES) * len(cases)
    assert counts["messages"] == sum(x["messages"] for x in matrix)
    assert counts["outcomeDifference"] == by_pair["static/oog"]["messages"] > 0
    return dict(
        totals=counts,
        byLeanEels=by_pair,
        byCategory=by_group,
        programs=matrix,
        samples=witnesses,
        scheduleSHA256=digest(schedule.read_bytes()),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="save full per-program results and sampled messages")
    args = parser.parse_args()
    if args.output and args.output.exists():
        parser.error(f"output already exists: {args.output}")
    if not __debug__ or version("ethereum-execution") != "2.20.0":
        raise RuntimeError("Run with assertions enabled and ethereum-execution==2.20.0")
    cases = list(programs())
    assert len(set(c.name for c in cases)) == len(cases)
    assert len(set(generate(c)[0] for c in cases)) == len(cases)
    assert len(cases) == 92
    with tempfile.TemporaryDirectory(prefix="log-replay-") as folder:
        root = Path(folder)
        export_info = prepare(BINS / "decompile", root, cases)
        result = replay(BINS / "log_replay", root, cases, export_info)
    assert result["totals"]["messages"] == 295733
    result.update(
        schema="log-cross-v1",
        cliSHA256=export_info["cliSHA256"],
        eels=version("ethereum-execution"),
        python=platform.python_version(),
        profiles=PROFILES,
        contexts=[
            dict(
                tag=c.tag,
                owner=c.owner.to_bytes(20, "big").hex(),
                codeAddress=c.code_addr.to_bytes(20, "big").hex(),
                callValue=word(c.value).hex(),
                static=c.static,
                calldata=c.data.hex(),
            )
            for c in contexts()
        ],
    )
    data = json.loads((ROOT / "lake-manifest.json").read_text())
    result["pins"] = {pkg["name"]: pkg["rev"] for pkg in data["packages"]}
    if args.output:
        with args.output.open("x", encoding="utf-8") as handle:
            json.dump(result, handle, indent=2, sort_keys=True)
            handle.write("\n")
    print(json.dumps(result["totals"], sort_keys=True))


if __name__ == "__main__":
    main()
