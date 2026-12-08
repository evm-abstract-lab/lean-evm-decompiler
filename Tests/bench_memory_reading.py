#!/usr/bin/env python3
"""Compare prebuilt CLI reading views; report time, peak RSS and visible effects.

Uses wait4 on Unix so each sample has its own peak RSS. It never builds the
executables or includes GitHub CI time. Run when other CPU-heavy work is idle.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sample(binary, fixture, cwd, version, repetition):
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as errors:
        start = time.perf_counter()
        process = subprocess.Popen(
            [str(binary), "--file", str(fixture)], cwd=cwd,
            stdin=subprocess.DEVNULL, stdout=output, stderr=errors,
        )
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter() - start
        errors.seek(0)
        stderr = errors.read().decode("utf-8", errors="replace")
        if process.returncode:
            raise RuntimeError(f"{version}/{fixture.stem}: {process.returncode}: {stderr}")
        output.seek(0)
        text = output.read().decode("utf-8")
    return {
        "version": version, "fixture": fixture.stem, "repetition": repetition,
        "seconds": elapsed,
        # macOS reports bytes; Linux and the other supported Unix hosts use KiB.
        "peak_rss_bytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
        "lines": len(text.splitlines()), "bytes": len(text.encode("utf-8")),
        "mload": len(re.findall(r"\bmload\(", text)),
        "mstore": len(re.findall(r"\bmstore\(", text)),
        "mstore8": len(re.findall(r"\bmstore8\(", text)),
        "copies": len(re.findall(r"\b(?:mcopy|calldatacopy|codecopy|returndatacopy|extcodecopy)\(", text)),
        "byte_captures": len(re.findall(r"^\s*bytes\d+ =", text, re.M)),
        "byte_builder_loops": len(re.findall(r"^\s*for \(i\d+ = 0; i\d+ < wordCount\d+; i\d+ \+= 1\) \{", text, re.M)),
        "storage_word_snapshots": text.count("storage_words_at("),
        "max_line_length": max(map(len, text.splitlines()), default=0),
        "raw_return": text.count("return_bytes(memory["),
        "raw_revert": len(re.findall(r"\brevert_bytes\((?:match_bytes\()?memory\[", text)),
        "raw_hash": text.count("keccak256(memory["),
        "loop_tail_reads": len(re.findall(r"^\s*v\d+ = lastWord\d+$", text, re.M)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not hasattr(os, "wait4") or args.rounds < 1:
        parser.error("requires Unix wait4 and a positive number of rounds")
    root = Path(__file__).resolve().parents[1]
    versions = [("baseline", args.baseline.resolve()), ("candidate", args.candidate.resolve())]
    samples = []
    for name in ("weth9", "router02"):
        fixture = root / "Tests" / "Fixtures" / (name + ".hex")
        for repetition in range(args.rounds):
            # Alternate order to avoid consistently charging cold runs to one version.
            for version, binary in versions[::1 if repetition % 2 == 0 else -1]:
                result = sample(binary, fixture, root, version, repetition)
                samples.append(result)
                print(json.dumps(result), flush=True)
    summary = []
    for name in ("weth9", "router02"):
        for version, _ in versions:
            rows = [s for s in samples if s["fixture"] == name and s["version"] == version]
            summary.append({
                "fixture": name, "version": version,
                "median_seconds": statistics.median(s["seconds"] for s in rows),
                "median_peak_rss_bytes": statistics.median(s["peak_rss_bytes"] for s in rows),
                "mload": rows[0]["mload"], "mstore": rows[0]["mstore"],
                "mstore8": rows[0]["mstore8"], "copies": rows[0]["copies"],
                "byte_captures": rows[0]["byte_captures"], "lines": rows[0]["lines"],
                "bytes": rows[0]["bytes"],
                "byte_builder_loops": rows[0]["byte_builder_loops"],
                "storage_word_snapshots": rows[0]["storage_word_snapshots"],
                "max_line_length": rows[0]["max_line_length"],
                "raw_return": rows[0]["raw_return"], "raw_revert": rows[0]["raw_revert"],
                "raw_hash": rows[0]["raw_hash"], "loop_tail_reads": rows[0]["loop_tail_reads"],
            })
    metadata = {
        "platform": platform.platform(), "logical_cpus": os.cpu_count(),
        "rounds": args.rounds,
        "binary_sha256": {name: digest(path) for name, path in versions},
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps({"metadata": metadata, "samples": samples, "summary": summary}, indent=2) + "\n")
    print(json.dumps({"summary": summary}, indent=2))


if __name__ == "__main__":
    main()
