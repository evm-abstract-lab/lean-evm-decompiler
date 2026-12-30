"""Compare two warm decompiler processes on local runtime hex files.

Run with Python 3.10+ and redirect stdout to save the JSON report.
Each runtime contributes once to the size comparison. Timings include
the complete wire response. Verification and JSON parsing are untimed.
The first executable alternates by input and round. Independent starts
reverse the launch order and let the user inspect process variation.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time


def digest(data):
    return sha256(data).hexdigest()


def fingerprint(path):
    h = sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def distribution(ns):
    ordered = sorted(ns)
    result = {"sum": round(sum(ns) / 1e6, 3)}
    for p in (50, 95, 99):
        result[f"p{p}"] = round(ordered[math.ceil(len(ns) * p / 100) - 1] / 1e6, 3)
    return result


def describe(record):
    if record["status"] == "hir-only" and not ({"reading", "text"} & record.keys()):
        return {k: record[k] for k in ("status", "pc", "reason")}
    if record["status"] != "certified":
        raise ValueError("unrecognized or inconsistent batch result")
    text, reading = record["text"].encode(), record["reading"].encode()
    return dict(
        status="certified",
        lines=len(reading.splitlines()),
        readingBytes=len(reading),
        formalBytes=len(text),
        readingSha256=digest(reading),
        formalSha256=digest(text),
    )


@contextmanager
def server(cli, profile, timeout, worker):
    command = [cli, "batch-lang", "--jobs", "1", "--reading-context", profile]
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env) as process:
        index = 0

        def exchange(data):
            start = time.perf_counter_ns()
            process.stdin.write(data)
            process.stdin.flush()
            line = process.stdout.readline()
            return line, time.perf_counter_ns() - start

        def request(code):
            nonlocal index
            line, elapsed = worker.submit(exchange, code.hex().encode() + b"\n").result(timeout=timeout)
            record = json.loads(line)
            if record["index"] != index:
                raise ValueError(f"unexpected response for request {index}")
            index += 1
            return record, elapsed

        try:
            warm, _ = request(bytes.fromhex("60015f5260205ff3"))
            if describe(warm)["status"] != "certified":
                raise ValueError("the warm-up program did not produce a document")
            yield request
            process.stdin.close()
            if process.wait(timeout) or process.stdout.read(1):
                raise RuntimeError(f"unexpected termination or extra data from {cli}")
        finally:
            if process.poll() is None:
                process.kill()


def benchmark(binaries, programs, starts, rounds, profile, timeout):
    signatures = {key: fingerprint(cli) for key, cli in binaries.items()}
    sides = tuple(binaries)
    reports = [dict(file=path.name, bytes=len(code), sourceSha256=digest(code)) for path, code in programs]
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=1) as worker:

        def saved(i, side):
            return Path(folder) / f"{i}-{side}.evm"

        def record(side, index, answer, elapsed):
            row = reports[index]
            info = describe(answer)
            if side not in row:
                row[side] = dict(result=info, elapsedNs=[])
                if info["status"] == "certified":
                    saved(index, side).write_bytes(answer["text"].encode())
            if row[side]["result"] != info:
                raise ValueError(f"output changed across rounds for input {index} on {side}")
            row[side]["elapsedNs"].append(elapsed)

        for start in range(starts):
            order = sides if start % 2 == 0 else sides[::-1]
            with ExitStack() as stack:
                calls = {k: stack.enter_context(server(binaries[k], profile, timeout, worker)) for k in order}
                for rep in range(rounds):
                    for i, (_, code) in enumerate(programs):
                        for side in order if (rep + i) % 2 == 0 else reversed(order):
                            record(side, i, *calls[side](code))

        # Replay the exact first response only after both processes exit.
        for i, (_, code) in enumerate(programs):
            for side, cli in binaries.items():
                cell = reports[i][side]
                ns = cell["elapsedNs"]
                cell["wallMs"] = distribution(ns)
                cell["byStartMs"] = [distribution(ns[i : i + rounds]) for i in range(0, len(ns), rounds)]
                if cell["result"]["status"] == "certified":
                    subprocess.run(
                        [cli, "verify-text", saved(i, side), "--source", code.hex()],
                        stdout=subprocess.DEVNULL,
                        check=True,
                        timeout=timeout,
                        env=dict(os.environ, LEAN_NUM_THREADS="1"),
                    )
                    reading = subprocess.check_output(
                        [cli, "--reading-context", profile, "--stdin"],
                        input=code.hex().encode(),
                        timeout=timeout,
                        env=dict(os.environ, LEAN_NUM_THREADS="1"),
                    )
                    if not reading.endswith(b"\n") or digest(reading[:-1]) != cell["result"]["readingSha256"]:
                        raise ValueError(
                            f"reading differs between batch and direct output for input {i} on {side}"
                        )
                    cell["verified"] = True
    if signatures != {key: fingerprint(cli) for key, cli in binaries.items()}:
        raise ValueError("a binary changed during the benchmark")
    common = [r for r in reports if all(r[s].get("verified") for s in sides)]
    totals = {}
    for side in sides:
        totals[side] = dict(
            certified=sum(r[side].get("verified", False) for r in reports),
            wallMs=distribution([n for r in reports for n in r[side]["elapsedNs"]]),
            commonLines=sum(r[side]["result"]["lines"] for r in common),
            commonReadingBytes=sum(r[side]["result"]["readingBytes"] for r in common),
        )
    return dict(
        profile=profile,
        starts=starts,
        rounds=rounds,
        binarySha256=signatures,
        uniqueInputs=len(programs),
        common=len(common),
        gained=totals["candidate"]["certified"] - len(common),
        lost=totals["baseline"]["certified"] - len(common),
        totals=totals,
        results=reports,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--cli", type=Path, default=Path(".lake/build/bin/decompile"))
    parser.add_argument("--starts", type=int, default=1, help="independent pairs of processes")
    parser.add_argument("--rounds", type=int, default=10, help="requests per file and process")
    parser.add_argument("--timeout", type=float, default=90)
    parser.add_argument("--profile", choices=("evm64", "unrestricted"), default="evm64")
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    if min(args.starts, args.rounds) < 1 or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("starts, rounds and timeout must be positive and finite")
    programs = []
    seen = set()
    for path in args.files:
        try:
            value = path.read_text(encoding="ascii").strip()
            code = bytes.fromhex(value[2:] if value[:2].lower() == "0x" else value)
        except (OSError, ValueError) as error:
            parser.error(f"invalid runtime hex in {path} ({error})")
        if code in seen:
            parser.error(f"duplicate runtime in {path}")
        seen.add(code)
        programs.append((path, code))
    try:
        binaries = dict(baseline=args.baseline.resolve(strict=True), candidate=args.cli.resolve(strict=True))
        result = benchmark(binaries, programs, args.starts, args.rounds, args.profile, args.timeout)
    except TimeoutError:
        parser.error("batch request timed out")
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
