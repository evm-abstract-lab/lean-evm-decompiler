#!/usr/bin/env python3
"""Measure complete public language documents on a deterministic code-hash sample."""

import argparse
import collections
import csv
import hashlib
import io
import json
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SEED = "lang-coverage-v1"
TABLE = "gigahorse_stake_to_bytecode_worklist"
RAW_MEMORY = re.compile(rb"\bevm\.(?:mload|mstore8?|mcopy|msize|\w+copy|\w+\.memory)\(")


def fetch_sample(db, limit, seed, exclude=()):
    # Keep ranking independent of the output. Only previously seen input
    # hashes may be removed, before choosing the requested number of rows.
    excluded = set(exclude)
    if any(not re.fullmatch("[0-9a-f]{64}", h) for h in excluded):
        raise ValueError("expected one lowercase code hash per line")
    omit = ""
    if excluded:
        hashes = ",".join(f"(from_hex('{h}'))" for h in sorted(excluded))
        omit = f"ANTI JOIN (VALUES {hashes}) AS seen(code_hash) USING (code_hash)"
    query = f"""SET threads=3;
    WITH picks AS (
        SELECT code_hash FROM {TABLE} {omit}
        ORDER BY sha256(code_hash || from_hex('{seed.encode().hex()}')), code_hash LIMIT {limit}
    )
    SELECT lower(hex(code_hash)) AS hash, lower(hex(bytecode)) AS bytecode
    FROM {TABLE} JOIN picks USING (code_hash) ORDER BY code_hash"""
    output = subprocess.check_output(["duckdb", "-readonly", "-csv", db], input=query + ";\n", text=True)
    rows = list(csv.DictReader(io.StringIO(output)))
    if (len(rows) != limit or len({row["hash"] for row in rows}) != limit or
            any(row["hash"] in excluded for row in rows)):
        raise ValueError("database must supply the requested number of distinct code hashes")
    return rows


def run_one(cli, row, timeout, verify, reading=False):
    started = time.monotonic()
    phase = "formal"
    try:
        p = subprocess.run([cli, "--formal", "--stdin"], input=row["bytecode"].encode(),
                           capture_output=True, timeout=timeout)
        elapsed = time.monotonic() - started
        data = {"hash": row["hash"], "bytes": len(row["bytecode"]) // 2, "ms": round(elapsed * 1000)}
        if p.returncode == 1 and not p.stdout and p.stderr.startswith(b"HIR only"):
            data.update(status="hir-only", diagnostic=p.stderr.decode().strip())
        elif p.returncode == 0 and p.stdout.startswith(b"evm-lang osaka message evm64\n"):
            if RAW_MEMORY.search(p.stdout):
                data.update(status="raw-memory", diagnostic="unexpected frame-memory primitive")
                return data
            data.update(status="certified", documentBytes=len(p.stdout),
                        sharedBuffer=b'mut buffer = hex"";\n' in p.stdout)
            if verify:
                phase = "verify-text"
                with tempfile.TemporaryDirectory() as temp:
                    path = Path(temp) / "output.evm"
                    path.write_bytes(p.stdout)
                    replay_start = time.monotonic()
                    check = subprocess.run([cli, "verify-text", path, "--source", row["bytecode"]],
                                           capture_output=True, timeout=timeout)
                    data["replayMs"] = round((time.monotonic() - replay_start) * 1000)
                    if check.returncode:
                        data.update(status="replay-failed", diagnostic=check.stderr.decode().strip())
                        return data
            if reading:
                phase = "reading"
                start = time.monotonic()
                visible = subprocess.run([cli, "--stdin"], input=row["bytecode"].encode(),
                                         capture_output=True, timeout=timeout)
                data["readingMs"] = round((time.monotonic() - start) * 1000)
                if visible.returncode or not visible.stdout.endswith(b"\n"):
                    data.update(status="reading-failed", diagnostic=visible.stderr.decode(errors="replace").strip())
                    return data
                body = visible.stdout[:-1]
                lines = body.splitlines()
                data.update(readingBytes=len(body), readingLines=len(lines),
                            longLines=sum(len(line) > 160 for line in lines),
                            bindings=body.count(b"let "), conversions=body.count(b"bool.word("),
                            readingSha256=hashlib.sha256(body).hexdigest(),
                            documentSha256=hashlib.sha256(p.stdout).hexdigest())
        else:
            data.update(status="error", diagnostic=p.stderr.decode(errors="replace").strip())
        return data
    except subprocess.TimeoutExpired:
        return {"hash": row["hash"], "bytes": len(row["bytecode"]) // 2,
                "status": "timeout", "phase": phase}


def paired(cli, baseline, index, row, timeout, verify, reading):
    """Run both executables on one runtime, alternating order by sample index."""
    if baseline is None:
        return run_one(cli, row, timeout, verify, reading)
    order = (cli, baseline) if index % 2 else (baseline, cli)
    first, second = (run_one(exe, row, timeout, verify, reading) for exe in order)
    trial, old = (first, second) if index % 2 else (second, first)
    return {**trial, "baseline": old}


def distribution(values):
    """Nearest-rank percentiles of measured observations, without interpolation."""
    xs = sorted(values)
    return {"sum": sum(xs), "p50": xs[(len(xs) - 1) // 2],
            "p95": xs[(95 * len(xs) - 1) // 100], "max": xs[-1]}


def paired_metrics(results):
    common = [row for row in results if row["status"] == row["baseline"]["status"] == "certified"]
    metrics = {}
    if common:
        for key in ("ms", "readingMs", "replayMs", "documentBytes", "readingBytes",
                    "readingLines", "longLines", "bindings", "conversions"):
            if key not in common[0]:
                continue
            old = [row["baseline"][key] for row in common]
            new = [row[key] for row in common]
            metrics[key] = {"baseline": distribution(old), "candidate": distribution(new),
                            "lower": sum(a < b for a, b in zip(new, old)),
                            "higher": sum(a > b for a, b in zip(new, old))}
    return {"common": len(common), "metrics": metrics}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", required=True, type=Path)
    parser.add_argument("--baseline", type=Path, help="compare another binary on each identical input")
    parser.add_argument("--reading", action="store_true", help="also measure the default reading projection")
    parser.add_argument("--database", required=True, type=Path)
    parser.add_argument("--limit", type=int, default=256)
    parser.add_argument("--seed", default=SEED)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--exclude-hashes", type=Path, help="file of previously sampled code hashes, one per line")
    parser.add_argument("--timeout", type=float, default=15)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--verify-text", action="store_true")
    args = parser.parse_args()
    if min(args.limit, args.workers, args.timeout) <= 0:
        parser.error("limits, workers and timeout must be positive")
    exclude = args.exclude_hashes.read_text().splitlines() if args.exclude_hashes else []
    rows = fetch_sample(args.database, args.limit, args.seed, exclude)
    cli = args.cli.resolve(strict=True)
    baseline = args.baseline.resolve(strict=True) if args.baseline else None

    def measure(item):
        i, row = item
        return paired(cli, baseline, i, row, args.timeout, args.verify_text, args.reading)

    with ThreadPoolExecutor(args.workers) as pool:
        results = list(pool.map(measure, enumerate(rows)))
    counts = dict(collections.Counter(row["status"] for row in results))
    sample_id = hashlib.sha256("\n".join(r["hash"] for r in rows).encode()).hexdigest()
    report = {"seed": args.seed, "table": TABLE, "sampleHashesSha256": sample_id,
              "inputs": len(rows), "counts": counts, "verifyText": args.verify_text, "results": results}
    if exclude:
        report["excludedHashesSha256"] = hashlib.sha256("\n".join(sorted(set(exclude))).encode()).hexdigest()
    if args.reading:
        report["measureReading"] = True
    failed = any(kind not in ("certified", "hir-only") for kind in counts)
    if baseline:
        old = collections.Counter(r["baseline"]["status"] for r in results)
        gains = sum(r["baseline"]["status"] == "hir-only" and r["status"] == "certified" for r in results)
        losses = sum(r["baseline"]["status"] == "certified" and r["status"] != "certified" for r in results)
        report.update(baselineCounts=dict(old), gained=gains, lost=losses,
                      workers=args.workers, timeoutSeconds=args.timeout, comparison=paired_metrics(results))
        for name, binary in [("cliSha256", cli), ("baselineSha256", baseline)]:
            with binary.open("rb") as stream:
                report[name] = hashlib.file_digest(stream, "sha256").hexdigest()
        failed = failed or bool(losses) or any(kind not in ("certified", "hir-only") for kind in old)
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: v for key, v in report.items() if key != "results"}))
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
