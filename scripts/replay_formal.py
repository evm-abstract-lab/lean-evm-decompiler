"""Recheck a particular source/document pair with the pinned Lean kernel.

Run after building the libraries. Read the exact --formal bytes, including
the resource annotation. Converting CRLF or trimming a trailing newline
would prove a claim about a different file. The generated theorem embeds
the supplied source and text directly. No native checker result is a premise.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]


def has_jumpi(source: bytes) -> bool:
    """Select a proof search order. Lean checks all instruction boundaries."""
    pc = 0
    while pc < len(source):
        op = source[pc]
        if op == 0x57:
            return True
        pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    return False


def theorem(source: bytes, document: bytes) -> str:
    # Only literal ASCII and LF can appear in canonical documents. Quoting
    # via JSON escapes quotes, backslashes and LF even for rejected inputs.
    if not re.fullmatch(rb"[ -~\n]*", document):
        raise ValueError("expected an ASCII document with LF line breaks")
    if not document.startswith((b"evm-lang osaka message evm64\n", b"evm-lang osaka message unrestricted\n")):
        raise ValueError("expected the complete --formal document with its evm-lang osaka message header")
    # Only the two validated constructor names can enter the proof script.
    profile = "unrestricted" if document.startswith(b"evm-lang osaka message unrestricted\n") else "evm64"
    data = ", ".join(map(str, source))
    literal = json.dumps(document.decode("ascii"))
    # Some hash-table operations in native branch discovery depend on
    # the platform word size, which the kernel cannot reduce. Try direct
    # region proofs first. Both paths prove the very same statement.
    branch = ""
    module = "Decompiler.High"
    if has_jumpi(source):
        module = "Decompiler.High.KernelReplay"
        branch = f"""  | apply Decompiler.High.KernelReplay.sound (p := .{profile})
    decide +kernel
"""
    return f"""import {module}
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Decompiler.High DecompilerBase.Structured
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private def delivered_source : ByteArray := ByteArray.mk #[{data}]
theorem delivered_document :
    DecompilerBase.Structured.FinalTextCorrect delivered_source {literal} := by
  first
{branch}  | apply Decompiler.High.verifyText_sound
    decide +kernel
  -- The shared Keccak symbol is opaque. Decidable equality can get stuck
  -- comparing two identical symbolic digests. Reconstruct the producer's
  -- candidate and prove its result by definitional equality in that case.
  -- The entire supplied document must still parse to that exact candidate
  -- with the source-derived charges and exit action.
  | let checked := (DecompilerBase.Formal.analyze delivered_source).toOption.get (by decide +kernel)
    let term := (Recovery.candidate delivered_source checked.rows).get (by decide +kernel +revert)
    let op := match Witness.action checked.schedule with
      | .returned _ => "return"
      | .reverted _ => "revert"
      | .stop => "stop"
    refine Witness.checkedPresentation
      (doc := {{ (Witness.present checked.schedule (.apply op [] [term])) with entryGas := .{profile} }})
      (Witness.computation_finite (body := .apply op [] [term]) ?_ checked.correct) ?_
    · with_unfolding_all first | apply computesPure | apply computesPureRevert
      rfl'
    · decide +kernel +revert

run_cmd do
  let dependencies ← Lean.collectAxioms `delivered_document
  for name in dependencies do
    unless [`propext, `Classical.choice, `Quot.sound].contains name do
      Lean.throwError m!"unexpected axiom: {{name}}"
#print axioms delivered_document
"""


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("document", type=Path, help="complete document emitted by decompile --formal")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--source", help="external expected bytecode, in hex")
    source.add_argument("--source-file", type=Path, help="external hex file")
    parser.add_argument("--save-proof", type=Path, help="save the checked .lean source")
    args = parser.parse_args()
    code = args.source if args.source is not None else args.source_file.read_text()
    clean = "".join(code.split())
    if clean[:2].lower() == "0x":
        clean = clean[2:]
    document = args.document.read_bytes()
    script = theorem(bytes.fromhex(clean), document)
    with TemporaryDirectory(prefix="formal-replay-") as tmp:
        path = Path(tmp) / "Delivered.lean"
        path.write_text(script, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT)
        if result.returncode:
            print("No kernel proof obtained. Check the document, source and Lean diagnostics.",
                  file=sys.stderr)
            return 1
    if args.save_proof is not None:
        # A previous proof or the supplied document must not be overwritten.
        with args.save_proof.open("x", encoding="utf-8") as output:
            output.write(script)
    print("Kernel checked FinalTextCorrect for the supplied source and complete document.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
