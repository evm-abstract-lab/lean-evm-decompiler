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


def fetch_sample(db, limit, seed):
    query = f"""SET threads=3;
    WITH picks AS (
        SELECT code_hash FROM {TABLE}
        ORDER BY sha256(code_hash || from_hex('{seed.encode().hex()}')), code_hash LIMIT {limit}
    )
    SELECT lower(hex(code_hash)) AS hash, lower(hex(bytecode)) AS bytecode
    FROM {TABLE} JOIN picks USING (code_hash) ORDER BY code_hash"""
    output = subprocess.check_output(["duckdb", "-readonly", "-csv", db, "-c", query], text=True)
    rows = list(csv.DictReader(io.StringIO(output)))
    if len(rows) != limit or len({row["hash"] for row in rows}) != limit:
        raise ValueError("database must supply the requested number of distinct code hashes")
    return rows


def run_one(cli, row, timeout, verify):
    started = time.monotonic()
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
                with tempfile.TemporaryDirectory() as temp:
                    path = Path(temp) / "output.evm"
                    path.write_bytes(p.stdout)
                    replay_start = time.monotonic()
                    check = subprocess.run([cli, "verify-text", path, "--source", row["bytecode"]],
                                           capture_output=True, timeout=timeout)
                    data["replayMs"] = round((time.monotonic() - replay_start) * 1000)
                    if check.returncode:
                        data.update(status="replay-failed", diagnostic=check.stderr.decode().strip())
        else:
            data.update(status="error", diagnostic=p.stderr.decode(errors="replace").strip())
        return data
    except subprocess.TimeoutExpired:
        return {"hash": row["hash"], "bytes": len(row["bytecode"]) // 2, "status": "timeout"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", required=True, type=Path)
    parser.add_argument("--database", required=True, type=Path)
    parser.add_argument("--limit", type=int, default=256)
    parser.add_argument("--seed", default=SEED)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--timeout", type=float, default=15)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--verify-text", action="store_true")
    args = parser.parse_args()
    if min(args.limit, args.workers, args.timeout) <= 0:
        parser.error("limits, workers and timeout must be positive")
    rows = fetch_sample(args.database, args.limit, args.seed)
    cli = args.cli.resolve(strict=True)
    with ThreadPoolExecutor(args.workers) as pool:
        results = list(pool.map(lambda row: run_one(cli, row, args.timeout, args.verify_text), rows))
    counts = dict(collections.Counter(row["status"] for row in results))
    sample_id = hashlib.sha256("\n".join(r["hash"] for r in rows).encode()).hexdigest()
    report = {"seed": args.seed, "table": TABLE, "sampleHashesSha256": sample_id,
              "inputs": len(rows), "counts": counts, "verifyText": args.verify_text, "results": results}
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: v for key, v in report.items() if key != "results"}))
    return int(any(kind not in ("certified", "hir-only") for kind in counts))


if __name__ == "__main__":
    raise SystemExit(main())
