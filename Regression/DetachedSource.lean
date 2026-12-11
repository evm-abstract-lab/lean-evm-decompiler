import Decompiler

namespace Regression.DetachedSource

open Decompiler EvmSemantics

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def trailer (middle : UInt8 := 8) : List UInt8 :=
  -- CBOR { "solc": h'000800' }, followed by its two-byte body length.
  [0xa1,0x64,0x73,0x6f,0x6c,0x63,0x43,0,middle,0,0,10]

def run : IO Unit := do
  for front in [([0x00] : List UInt8),[0x00,0x52,0x20]] do
    let code : ByteArray := ⟨(front ++ trailer).toArray⟩
    let p := decompile fullTrace code
    let text := renderSourceOrder p
    check (text.contains s!"metadata [{front.length}, {code.size})" &&
      text.contains "solc = 0.8.0" && !text.contains "memory[" && !text.contains "mstore(")
      "checked detached trailer was rendered as executing memory instructions"
    if front.length == 3 then
      check (text.contains "data [1, 3) = 0x5220")
        "literal bytes before the trailer disappeared from the source-order view"
    check (p.source == code && (renderSSA p).contains "LOG1")
      "metadata presentation changed or hid the underlying physical SSA image"
  -- None of these trailers is safely detachable: ordinary fallthrough,
  -- JUMPI's untaken edge, an actual JUMPDEST in the trailer, or a CBOR start
  -- swallowed by a PUSH immediate. Parsing CBOR alone is never sufficient.
  for bytes in [([0x5f,0x50] : List UInt8) ++ trailer,
      [0x5f,0x5f,0x57] ++ trailer,
      [0x5f,0x35,0x56] ++ trailer 0x5b,
      [0x60] ++ trailer] do
    let p := decompile fullTrace ⟨bytes.toArray⟩
    check (!(renderSourceOrder p).contains "metadata [")
      "reachable, targetable or unaligned trailer was incorrectly suppressed"

end Regression.DetachedSource
