"""Recheck a particular source/document pair with the pinned Lean kernel.

Run after building the libraries. Reading bytes rather than lines is deliberate:
neither CRLF normalization nor a trailing newline is part of either grammar.
The generated theorem contains the supplied bytes and supplied text directly.
No native checker result or external proof file is trusted as a premise.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]


def contract(document: bytes) -> tuple[str, str]:
    """Choose a fixed contract from the literal first line of the document."""
    header = document.partition(b"\n")[0]
    if header == b"evm-lang/1 osaka message":
        return "FinalTextCorrect", "Decompiler.Formal.verifyText_sound"
    if header == b"evm-lang/2 osaka pure":
        return "ExpressionTextCorrect", "DecompilerBase.Formal.checkExpression_sound"
    raise ValueError("expected an evm-lang/1 osaka message or evm-lang/2 osaka pure document")


def theorem(source: bytes, document: bytes) -> str:
    # Only literal ASCII and LF can appear in canonical documents. Quoting
    # via JSON escapes quotes, backslashes and LF even for rejected inputs.
    if not re.fullmatch(rb"[ -~\n]*", document):
        raise ValueError("expected an ASCII document with LF line breaks")
    proposition, proof = contract(document)
    data = ", ".join(map(str, source))
    literal = json.dumps(document.decode("ascii"))
    return f"""import Decompiler.Formal
import DecompilerBase.Formal.Expression
import Lean.Util.CollectAxioms
import Lean.Elab.Command
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem delivered_document :
    DecompilerBase.Formal.{proposition} (ByteArray.mk #[{data}]) {literal} := by
  apply {proof}
  decide +kernel

run_cmd do
  let dependencies ← Lean.collectAxioms `delivered_document
  for name in dependencies do
    unless [`propext, `Classical.choice, `Quot.sound].contains name do
      Lean.throwError m!"unexpected axiom: {{name}}"
#print axioms delivered_document
"""


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("document", type=Path, help="exact v1 (--formal) or v2 (--expression) document")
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
    print(f"Kernel checked {contract(document)[0]} for the supplied source and complete document.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
