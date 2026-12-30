"""Cross-check actual decompiler output with the Osaka message interpreter.

Run after lake build, with ethereum-execution==2.20.0 in a separate Python
3.12 environment. This optional comparison needs no RPC or chain data.
"""

from collections import Counter
import csv
from hashlib import sha256
from importlib.metadata import version
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from ethereum.forks.osaka.fork_types import Account, Address
from ethereum.forks.osaka.state import State, TransientStorage, get_storage, set_account
from ethereum.forks.osaka.vm import BlockEnvironment, Message, TransactionEnvironment
from ethereum.forks.osaka.vm.exceptions import OutOfGasError, Revert
from ethereum.forks.osaka.vm.interpreter import process_message
from ethereum_types.bytes import Bytes32
from ethereum_types.numeric import U64, U256, Uint

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "Tests"))
from formal_artifact import LabeledRuntime  # noqa: E402

ZERO = Bytes32(bytes(32))
CALLER = Address((77).to_bytes(20, "big"))
TARGET = Address((99).to_bytes(20, "big"))
MAX_WORD = 2**256 - 1


def selection(guard, predicate, reverse, env):
    """Two comparisons with optional intervening effects or an altered operand."""
    r = LabeledRuntime()
    r.emit("3334" if env else "5f35602035")
    r.emit("8181")

    def pick(label, op, swapped):
        r.emit("8181" + op)
        r.target("take" + label)
        r.emit("57")
        if not swapped:
            r.emit("90")
        r.jump("end" + label)
        r.label("take" + label)
        if swapped:
            r.emit("90")
        r.label("end" + label)

    pick("a", "10", False)
    if guard in ("pass", "reject", "changing"):
        r.emit("8015" if guard == "reject" else "80")
        r.target("held")
        r.emit("575f80fd")
        r.label("held")
    elif guard == "write":
        r.emit("805f55")
    r.emit("91909290")
    if guard == "changing":
        r.emit("50604035")
    pick("b", predicate, reverse)
    r.emit("60005260205260405260605260805ff3")
    return r.finish()


def cases():
    programs = {
        "truncate2": "6101",
        "truncate3": "620102",
        "truncate32": "7f123456",
        "init96": "606060405260605ff3",
        "load96": "60606040526040515f5260205ff3",
        "undo": "60ff5f555f5ffd",
        "commit": "600160005560005460005260206000f3",
    }
    for guard, op, rev, env in product(
        ("pass", "reject", "none", "write", "changing"), ("10", "11"), (0, 1), (0, 1)
    ):
        programs[f"{guard}{op}{rev}{env}"] = selection(guard, op, rev, env)
    return programs


def execute(code, a, b, gas):
    data = b"".join(n.to_bytes(32, "big") for n in (a, b, 9))
    state = State()
    set_account(state, TARGET, Account(Uint(0), U256(10_000), code))
    set_account(state, CALLER, Account(Uint(0), U256(10_000), b""))
    block = BlockEnvironment(
        U64(1), state, Uint(30_000_000), [], Address(bytes(20)), Uint(1), Uint(1), U256(0), ZERO, U64(0), ZERO
    )
    tx = TransactionEnvironment(
        CALLER, Uint(0), Uint(gas), set(), set(), TransientStorage(), (), (), None, None
    )
    # Match the entry frame. The call value is an input, with no extra
    # balance transfer, signature checks, intrinsic gas or fee processing.
    frame = Message(
        block,
        tx,
        CALLER,
        TARGET,
        TARGET,
        Uint(gas),
        U256(b),
        data,
        TARGET,
        code,
        Uint(0),
        False,
        False,
        set(),
        set(),
        False,
        None,
    )
    out = process_message(frame)
    if isinstance(out.error, OutOfGasError):
        halt = "oog"
    elif isinstance(out.error, Revert):
        halt = "revert"
    elif out.error:
        raise out.error
    else:
        # All successful RETURNs in these programs have nonempty output.
        halt = "return" if out.output else "stop"
    top = str(int(out.stack[-1])) if out.stack else ""
    return (halt, int(out.gas_left), out.output.hex(), int(get_storage(state, TARGET, ZERO))), top


def main():
    if not __debug__ or version("ethereum-execution") != "2.20.0":
        raise SystemExit("Use ethereum-execution==2.20.0 and enable Python assertions")
    programs = cases()
    assert len(programs) == len(set(programs.values())) == 47
    optimized = set()
    with TemporaryDirectory() as folder:
        files = []
        for key, code in programs.items():
            path = Path(folder) / key
            files.append(str(path))
            path.with_suffix(".hex").write_text(code)
            text = subprocess.check_output([ROOT / ".lake/build/bin/decompile", "--formal", code])
            path.with_suffix(".evm").write_bytes(text)
            if b"branch(" in text:
                optimized.add(key)
        assert optimized == {f"{kind}100{env}" for kind in ("none", "pass", "reject") for env in (0, 1)}
        output = subprocess.check_output(
            ["lake", "env", "lean", "--run", "benchmarks/MessageResult.lean", *files], cwd=ROOT, text=True
        )

    stats = Counter()
    pairs = [(0, 0), (0, 1), (1, 0), (77, 77), (7, 3), (3, 100), (MAX_WORD, 100), (3, MAX_WORD)]
    budgets = [*range(201), 2100, 22100, 50000, 2**64 - 1]
    expected = product(programs, pairs, budgets)
    digest = sha256()
    for row, (name, pair, budget) in zip(csv.reader(output.splitlines()), expected, strict=True):
        key, a, b, gas, halt, left, data, slot, raw, top = row
        assert (key, (int(a), int(b)), int(gas)) == (name, pair, budget)
        observed = halt, int(left), data, int(slot)
        reference, ref_top = execute(bytes.fromhex(programs[name]), *pair, budget)
        assert observed == reference, (name, pair, budget, observed, reference)
        # EELS clears the exceptional frame balance. An opcode may also
        # have popped operands before failing. Neither exposes a stack
        # value to a suspended caller. Keep both raw differences visible.
        if int(raw) != reference[1]:
            assert halt == "oog" and reference[1] == 0
            stats["raw_gas_differences"] += 1
        if top != ref_top:
            assert halt == "oog"
            stats["raw_stack_top_differences"] += 1
        stats[halt] += 1
        stats["checked"] += 1
        stats["with_conditional_gas"] += int(name in optimized)
        digest.update(json.dumps([name, pair, budget, observed, raw, top, ref_top]).encode() + b"\n")
    assert stats["checked"] == 77080 and stats["with_conditional_gas"] == 9840
    print(
        json.dumps(
            dict(
                stats,
                eels=version("ethereum-execution"),
                programs=len(programs),
                results_sha256=digest.hexdigest(),
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
