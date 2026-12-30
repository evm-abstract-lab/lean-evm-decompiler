"""Check the optional Ethereum EthLib correspondence proofs with Lean 4.37.1.

After building the decompiler, run
    lake env python3 -B benchmarks/check_ethlib.py /path/to/EthLib --fresh

Only the fixed Git objects are read. Nothing is built in the supplied checkout.
The compiler, site, regression suite and acceptance auditor do not use this code.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter

REVISION = "696428fe85938ec7a8fad2466a993cefa99e7708"
HERE = Path(__file__).resolve().parent
IMPORTS = re.compile(r"^(?:public |private )?(?:meta )?import (?:all )?([\w.]+)", re.MULTILINE)


def imports(text):
    return [m for m in IMPORTS.findall(text) if m.startswith("EthLib.")]


def load_modules(repo, sources, proofs):
    """Read the pinned dependency closure without changing the user's worktree."""
    pending = [m for proof in proofs for m in imports(proof.read_text(encoding="utf-8"))]
    modules = {}
    while pending:
        module = pending.pop()
        if module in modules:
            continue
        if not re.fullmatch(r"EthLib(?:\.[A-Za-z0-9_]+)+", module):
            raise ValueError(f"unexpected module name {module}")
        path = module.replace(".", "/") + ".lean"
        blob = subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repo, "cat-file", "blob", f"{REVISION}:{path}"]
        )
        dest = sources / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(blob)
        modules[module] = imports(blob.decode("utf-8"))
        pending.extend(modules[module])
    return modules


def check(args, folder):
    sources, output = folder / "sources", folder / "objects"
    proofs = [HERE / "EthLibMemory.lean"]
    if not args.memory_only:
        # Resume imports the memory lemmas. Exit also uses the frame witness.
        proofs.extend(
            HERE / filename
            for filename in (
                "EthLibFrames.lean",
                "EthLibPush.lean",
                "EthLibLog.lean",
                "EthLibResume.lean",
                "EthLibExit.lean",
            )
        )
    example = HERE / "CallWindows.lean"
    roots = proofs if args.call_windows is None else [*proofs, example]
    modules = load_modules(args.checkout, sources, roots)
    print(f"Checking {len(modules)} unmodified modules at {REVISION}", flush=True)
    deps = TopologicalSorter(modules)
    deps.prepare()
    env = dict(os.environ, LEAN_PATH=str(output), LEAN_NUM_THREADS="1")

    def compile_module(name):
        relative = Path(*name.split("."))
        obj = (output / relative).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        src = (sources / relative).with_suffix(".lean")
        subprocess.run(["lean", "--root", sources, "-o", obj, src], env=env, check=True)

    with ThreadPoolExecutor(args.jobs) as pool:
        while deps.is_active():
            batch = deps.get_ready()
            list(pool.map(compile_module, batch))
            deps.done(*batch)

    env["LEAN_PATH"] += os.pathsep + os.environ["LEAN_PATH"]
    for proof in proofs:
        obj = output / proof.with_suffix(".olean").name
        print(f"Checking {proof.name}", flush=True)
        subprocess.run(
            [
                "lean",
                "-DautoImplicit=false",
                "-DwarningAsError=true",
                "--root",
                HERE,
                "-o",
                obj,
                proof,
            ],
            env=env,
            check=True,
        )
    # Fresh replay traverses all imports. One root checks the shared closure once.
    if args.fresh:
        entry = folder / "EthLibAudit.lean"
        entry.write_text("".join(f"import {p.stem}\n" for p in proofs), encoding="utf-8")
        obj = output / entry.with_suffix(".olean").name
        subprocess.run(["lean", "--root", folder, "-o", obj, entry], env=env, check=True)
        subprocess.run(["leanchecker", "--fresh", "--verbose", entry.stem], env=env, check=True)

    # The optional CSV exercises the Lean interpreters and serialization.
    # Its rows do not participate in the kernel proof.
    if args.call_windows is not None:
        rows = subprocess.check_output(
            ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run", example],
            env=env,
        )
        if not rows.startswith(b"op,p,n,") or len(rows.splitlines()) != 1321:
            raise ValueError("unexpected CALL output")
        with args.call_windows.open("xb") as handle:
            handle.write(rows)
        print(f"Wrote 1,320 CALL observations to {args.call_windows}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "checkout", type=Path, help="local Ethereum EthLib repository with the pinned commit"
    )
    parser.add_argument("--jobs", type=int, default=2, help="concurrent EthLib module builds")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--call-windows",
        type=Path,
        metavar="CSV",
        help="write a new CALL comparison file",
    )
    mode.add_argument(
        "--memory-only",
        action="store_true",
        help="check only the memory, buffer and quotation proofs",
    )
    parser.add_argument("--fresh", action="store_true", help="replay proofs with a fresh kernel")
    args = parser.parse_args()
    if args.call_windows is not None and args.call_windows.exists():
        parser.error(f"output already exists: {args.call_windows}")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not os.environ.get("LEAN_PATH"):
        parser.error("use lake env after building the decompiler")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.37.1," not in version:
        parser.error(f"expected Lean 4.37.1, found {version}")
    with tempfile.TemporaryDirectory(prefix="ethlib-check-") as root:
        check(args, Path(root))


if __name__ == "__main__":
    main()
