"""Compare each offline demonstration record to the Osaka interpreter.

Run in Python 3.12 with ethereum-execution==2.20.0. No network or RPC.
The state is local and synthetic. The extra setup bytecode places exactly
the desired values on the stack and in memory, with gas paid separately.
"""

import argparse
import csv
import hashlib
import itertools
import json
import sys
from collections import Counter
from importlib.metadata import version
from pathlib import Path

from ethereum.forks.osaka.fork_types import Account, Address
from ethereum.forks.osaka.state import State, TransientStorage, set_account
from ethereum.forks.osaka.vm import BlockEnvironment, Message, TransactionEnvironment
from ethereum.forks.osaka.vm.exceptions import (
    OutOfGasError,
    Revert,
    StackUnderflowError,
)
from ethereum.forks.osaka.vm.interpreter import process_message
from ethereum_types.bytes import Bytes32
from ethereum_types.numeric import U64, U256, Uint

ZERO = Bytes32(bytes(32))
LIMIT = (1 << 256) - 1
ORIGIN, PARENT, TARGET = [Address(n.to_bytes(20, "big")) for n in [77, 99, 90]]
BEFORE = bytes.fromhex("aabbccddeeff9988") + bytes(24)
INSIDE = bytes(28) + bytes.fromhex("f11234ab")


def push(value):
    # Even zero uses PUSH1, so each setup word costs 3 gas.
    width = max(1, (value.bit_length() + 7) // 8)
    assert width <= 32
    return bytes([0x5F + width]) + value.to_bytes(width, "big")


def store_word(memory):
    assert len(memory) == 32
    return push(int.from_bytes(memory, "big")) + push(0) + bytes.fromhex("52")


def invoke(child, gas, outer=b"", *, data=b""):
    """Run the child alone or a parent program with the child at TARGET."""
    state = State()
    for address, code in [(ORIGIN, b""), (PARENT, outer), (TARGET, child)]:
        set_account(state, address, Account(Uint(0), U256(10_000), code))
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
    to, code = (PARENT, outer) if outer else (TARGET, child)
    frame = Message(
        block,
        tx,
        ORIGIN,
        to,
        to,
        Uint(gas),
        U256(0),
        data,
        to,
        code,
        Uint(0),
        False,
        False,
        {TARGET},
        set(),
        False,
        None,
    )
    return process_message(frame)


def input_key(row):
    op = row["op"]
    p = LIMIT if row["p"] == "max" else int(row["p"])
    n, size, depth, gas = [int(row[k]) for k in ["n", "size", "depth", "gas"]]
    return op, (p, n), size, depth, gas


def check(row, key):
    op, (p, n), size, depth, gas = key
    # Child setup pays 12 gas for PUSH, PUSH, MSTORE and one word of growth.
    args = [p, n][:depth]
    child = store_word(INSIDE) + b"".join(map(push, reversed(args))) + bytes.fromhex(op)
    child_gas = gas + 12 + 3 * depth
    alone = invoke(child, child_gas)
    if not alone.error:
        outcome = "return"
        assert op == "f3"
    elif isinstance(alone.error, Revert):
        outcome = "revert"
        assert op == "fd"
    elif isinstance(alone.error, OutOfGasError):
        outcome = "oog"
    elif isinstance(alone.error, StackUnderflowError):
        outcome = "short"
    else:
        raise alone.error
    assert outcome == row["outcome"]
    assert int(alone.gas_left) == int(row["childB"])
    assert int(row["childA"]) == (
        gas if outcome in ("short", "oog") else int(alone.gas_left)
    )
    assert alone.output.hex() == row["outputA"] == row["outputB"]

    # Full CALL including a warm target (100 gas), with two retained stack words.
    offset = LIMIT if size == 0 else 2
    saved = [33, 17]
    stack = saved + [size, offset, 0, 0, 0, int.from_bytes(TARGET, "big"), child_gas]
    prefix = store_word(BEFORE) + b"".join(map(push, stack))
    parent = prefix + bytes.fromhex("f1")
    receipt = invoke(child, 40 + child_gas + 100 + 12 + 3 * len(stack), parent)
    assert not receipt.error
    assert int(receipt.gas_left) == int(row["parentA"]) == int(row["parentB"])
    assert int(receipt.pc) - len(prefix) == int(row["pcA"]) == int(row["pcB"]) == 1
    assert list(map(int, receipt.stack)) == saved + [int(row["flagA"])]
    assert int(receipt.stack[-1]) == int(row["flagB"]) == (outcome == "return")
    assert receipt.return_data.hex() == row["outputA"]
    assert len(receipt.memory) == 32 * int(row["wordsA"]) == int(row["lengthB"])
    assert receipt.memory[:8].hex() == row["memoryA"] == row["memoryB"]
    assert receipt.memory[8:] == BEFORE[8:]
    expected = bytearray(BEFORE)
    wrote = receipt.return_data[:size]
    if wrote:
        expected[offset : offset + len(wrote)] = wrote
    assert receipt.memory == expected


def main(path):
    if not __debug__ or version("ethereum-execution") != "2.20.0":
        raise SystemExit("Use ethereum-execution==2.20.0 and enable Python assertions")
    expected = set(
        itertools.product(
            ("f3", "fd"),
            ((31, 3), (29, 3), (64, 4), (LIMIT, 0)),
            (0, 1, 2, 3, 5),
            range(3),
            range(11),
        )
    )
    counts = Counter()
    diffs = 0
    data = path.read_bytes()
    for i, row in enumerate(csv.DictReader(data.decode("ascii").splitlines()), 2):
        try:
            key = input_key(row)
            if key not in expected:
                raise ValueError("duplicate or unexpected input")
            expected.remove(key)
            check(row, key)
        except Exception:
            print("Check failed at CSV line", i, row, file=sys.stderr)
            raise
        counts[row["outcome"]] += 1
        diffs += int(row["childA"]) != int(row["childB"])
    assert not expected and counts.total() == 1320
    print(
        json.dumps(
            dict(
                sampleSha256=hashlib.sha256(data).hexdigest(),
                package=version("ethereum-execution"),
                count=counts.total(),
                outcomes=counts,
                rawGasDifferences=diffs,
                checkedParents=counts.total(),
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "path", type=Path, help="CSV from check_ethlib.py --call-windows"
    )
    main(parser.parse_args().path)
