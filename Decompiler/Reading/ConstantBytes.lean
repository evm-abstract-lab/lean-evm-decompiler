import Decompiler.Reading.CaptureValues
import Decompiler.Reading.Finalize

namespace Decompiler.Reading.ConstantBytes

open EvmSemantics MemoryBytes

/-- The evaluator for a reference-free scalar is independent of the word
    environment. Unsupported operations retain their failure. -/
private def word? (e : Expr) : Option {w : UInt256 // ∀ env, e.eval env = some w} := do
  if closed : Finalize.refs e = [] then
    let base := fun _ : SSA.Ref => (0 : UInt256)
    match computed : e.eval base with
    | none => none
    | some w => return ⟨w,fun env => (Finalize.eval_eq_of_agrees env base e
        (by intro r member; simp [closed] at member)).trans computed⟩
  else none

private abbrev Known (v : Value) := {s : Sequence // ∀ env, v.eval env = some s}

/-- Fold the recovered byte value using the same sequence operations as
    Value.eval. A literal choice visits only its selected arm. Runtime
    snapshots, sources and unresolved scalar reads stay at their checkpoint. -/
private def evaluate : (v : Value) → Option (Known v)
  | .empty => some ⟨.zero 0,fun _ => rfl⟩
  | .word e => do
    let ⟨w,ok⟩ ← word? e
    return ⟨.ofBytes (IR.be32 w),by intro env; simp [Value.eval,ok]⟩
  | .byte e => do
    let ⟨w,ok⟩ ← word? e
    return ⟨.ofBytes ⟨#[UInt8.ofNat w.toNat]⟩,by intro env; simp [Value.eval,ok]⟩
  | .zero size => do
    let ⟨n,ok⟩ ← word? size
    return ⟨.zero n.toNat,by intro env; simp [Value.eval,ok]⟩
  | .concat left right => do
    let ⟨a,ha⟩ ← evaluate left
    let ⟨b,hb⟩ ← evaluate right
    return ⟨a.concat b,by intro env; simp [Value.eval,ha,hb]⟩
  | .slice bytes offset size | .imageSlice bytes offset size => do
    let ⟨s,hs⟩ ← evaluate bytes
    let ⟨p,hp⟩ ← word? offset
    let ⟨n,hn⟩ ← word? size
    return ⟨s.slice p.toNat n.toNat,by intro env; simp [Value.eval,hs,hp,hn]⟩
  | .select condition yes no => do
    let ⟨w,hw⟩ ← word? condition
    if zero : w.toNat = 0 then
      let ⟨s,hs⟩ ← evaluate no
      return ⟨s,by intro env; simp [Value.eval,hw,zero,hs]⟩
    else
      let ⟨s,hs⟩ ← evaluate yes
      return ⟨s,by intro env; simp [Value.eval,hw,zero,hs]⟩
  | .imageWrite before start words data => do
    let ⟨old,ho⟩ ← evaluate before
    let ⟨at_,hp⟩ ← word? start
    let ⟨chunk,hc⟩ ← evaluate data
    if legal : words = false ∨ chunk.size % 32 = 0 then
      return ⟨old.imageWrite at_.toNat words chunk,by intro env; simp [Value.eval,ho,hp,hc,legal,guard]⟩
    else none
  | .source .. | .saved .. | .region .. | .returnedPrefix .. | .storageWords .. => none

/-- Check the selected layout before expanding any output bytes. A small
    slice of a huge virtual sequence still fits the presentation budget. -/
def bounded? (plan : LayoutFacts.Plan) (maxBytes : Nat := 1024) :
    Option {s : Sequence // ∀ env, plan.eval env = some s} := do
  match plain : CaptureValues.plain? plan with
  | none => none
  | some value =>
    let ⟨s,ok⟩ ← evaluate value
    guard (s.size ≤ maxBytes)
    return ⟨s,fun env => (CaptureValues.plain?_eval env plan value plain).symm.trans (ok env)⟩

def materialize? (plan : LayoutFacts.Plan) (maxBytes : Nat := 1024) :
    Option {data : ByteArray // ∀ env, (plan.eval env).map Sequence.toBytes = some data} := do
  let ⟨s,ok⟩ ← bounded? plan maxBytes
  return ⟨s.toBytes,by intro env; rw [ok]; rfl⟩

end Decompiler.Reading.ConstantBytes
