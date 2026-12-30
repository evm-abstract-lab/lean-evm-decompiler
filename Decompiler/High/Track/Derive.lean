import Decompiler.High.Track.WordSources
import Decompiler.High.Track.EmptyViews
import Decompiler.High.Track.ResultKind
import Decompiler.High.Track.Intervals
import Decompiler.High.Track.Native
import Decompiler.High.Track.Size
import Decompiler.High.Track.UnarySizes
import Decompiler.High.Track.Indexed

/-!
Check each reached let binding against the current lexical environment.
Only single values can enter this table. Arithmetic is evaluated by the
language itself. Partial, observational and contextual operations have
separate rules and are never evaluated speculatively.
-/
namespace Decompiler.High.Track
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

namespace Fact

private def scalar (name : String) : Bool :=
  match name with
  | "+" | "-" | "*" | "<<" | ">>" | "&" | "|" | "^" => true
  | _ => false

/-- Preserve the outer price even when a dynamic offset reads only
    zeros. The proof uses the actual image at this point. -/
private def emptyRead (q : Context) (a : EvmLang.High.Expr) (fresh : q.pristine = true) :
    Fact q (.apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [.buffer,a,.literal (.uint 32)]]) :=
  ⟨.word 0,fun h hit => EmptyViews.load_zero (h.initial fresh) hit⟩

def derive (q : Context) : Nat → (e : EvmLang.High.Expr) → Fact q e
  | 0,e => atom q e
  | fuel+1,.apply "unpack_bytes" [.uint 256]
      [.apply "slice_zero_padded" [] [a,b,.literal (.uint n)]] =>
    if eq : n = 32 then
      if ok : a = .buffer ∧ q.pristine = true then
        eq.symm ▸ ok.1.symm ▸ emptyRead q b ok.2
      else eq.symm ▸ ((load? (derive q fuel a) (atom q b)).getD (unknown _ _))
    else unknown _ _
  | fuel+1,.apply "overlay" [] [a,b,.apply "pack_bytes" [.uint 256] [c]] =>
    (store? false (derive q fuel a) (atom q b) (derive q fuel c)).getD (unknown _ _)
  | fuel+1,.apply "overlay" [] [a,b,.apply "pack_bytes" [.uint 8] [c]] =>
    (store? true (derive q fuel a) (atom q b) (derive q fuel c)).getD (unknown _ _)
  | fuel+1,.apply "overlay" [] [a,b,.apply "slice_zero_padded" [] [c,d,n]] =>
    (copy? (derive q fuel a) (atom q b) (derive q fuel c) (atom q d) (atom q n)).getD (unknown _ _)
  | fuel+1,.apply "abi.packed_store" fields (a::xs) =>
    (packed? (derive q fuel a) fields xs).getD (unknown _ _)
  | fuel+1,.apply name [] [a,b] =>
    if scalar name then
      let l := derive q fuel a
      let r := derive q fuel b
      match binary? name l r <|> interval? name l r with
      | some result => result
      | none => scalarResult q name a b
    else scalarResult q name a b
  | fuel+1,.apply name [] [a] =>
    if name == "storage.bytes_length" || name == "abi.ceil32" || name == "abi.dynamic_size" then
      (size? name (derive q fuel a)).getD (unaryResult q name [] a)
    else unaryResult q name [] a
  | _+1,.apply name fields [a] => unaryResult q name fields a
  | _,e => atom q e

def updated {q e} (g : Fact q e) (saved : Sources.Saved q e) :=
  {q with buffer := g.info.cells?.getD [],sources := saved.sources,pristine := false}

theorem store {q e} {limit} (g : Fact q e) (saved : Sources.Saved q e) (ok : admissible true limit e = true) :
    Prefix q.holds (.setBuffer e) (.setBuffer e) (fun m x _ => (g.updated saved).holds m x) := by
  apply Prefix.store ok
  intro m env bs pre hit
  refine ⟨?_,pre.2,saved.valid pre hit,by simp [updated]⟩
  unfold updated
  cases eq : g.info.cells? with
  | none => simp [represents]
  | some cells =>
    obtain ⟨base,yes,kept⟩ := Info.content (g.sound pre hit) eq
    have same : bs = base.data.toList := Scalar.bytes.inj yes
    subst bs
    simpa using kept

end Fact

private def environment : String → Option Read
  | "evm.address" => some .address
  | "evm.origin" => some .origin
  | "evm.caller" => some .caller
  | "evm.callvalue" => some .callvalue
  | "evm.calldatasize" => some .calldatasize
  | "evm.codesize" => some .codesize
  | "evm.gasprice" => some .gasprice
  | "evm.returndatasize" => some .returndatasize
  | "evm.coinbase" => some .coinbase
  | "evm.timestamp" => some .timestamp
  | "evm.number" => some .number
  | "evm.prevrandao" => some .prevrandao
  | "evm.gaslimit" => some .gaslimit
  | "evm.chainid" => some .chainid
  | "evm.selfbalance" => some .selfbalance
  | "evm.basefee" => some .basefee
  | "evm.blobbasefee" => some .blobbasefee
  | _ => none

private def load : String → Option Load
  | "evm.calldataload" => some .calldata
  | "evm.sload" => some .storage
  | "evm.tload" => some .transient
  | "evm.balance" => some .balance
  | "evm.extcodesize" => some .extcodesize
  | "evm.extcodehash" => some .extcodehash
  | "evm.blockhash" => some .blockhash
  | "evm.blobhash" => some .blobhash
  | _ => none


structure InputValue (q : Context) (e : EvmLang.High.Expr) where
  info : Info
  output : EvmLang.High.Expr
  edits : Nat
  valid : Prefix q.holds e output (Fact.post q info)

private def observe {q : Context} {e : EvmLang.High.Expr} (ok : Prefix q.holds e e (oneWord q.holds)) :
    InputValue q e := ⟨.unsigned,e,0,by
  intro src d s x a b r h after
  apply ok r h
  intro t vs ready good
  obtain ⟨kept,w,rfl⟩ := good
  exact after ready ⟨kept,_,rfl,w,rfl⟩⟩

private def read? (q : Context) : (e : EvmLang.High.Expr) → Option (InputValue q e)
  | .apply "*" [] [.literal (.uint n),.apply "resource.paid_words" [] []] =>
    if h : n = 32 then h.symm ▸ some (observe sampleSize) else none
  | .apply "evm.gas" [] [] => some (observe sampleGas)
  | .apply name [] [] => do
    let a ← environment name
    if eq : name = a.name then return eq.symm ▸ observe (sample a)
    else none
  | .apply "abi.head" [] [.literal (.uint n)] =>
    if ok : 4+32*n.toNat < UInt256.size then some (observe (head n ok))
    else none
  | .apply name [] [base,i] =>
    if ok : indexed name ∧ admissibleList true limit [base,i] then
      some (observe (indexed_prefix ok.1 ok.2))
    else none
  | .apply name [] [arg] => do
    let op ← load name
    if ok : name = op.name ∧ admissible true limit arg then
      return ok.1.symm ▸ observe (op.through ok.2)
    else none
  | _ => none

private def foldable : EvmLang.High.Expr → Bool
  | .apply "unpack_bytes" .. | .apply "+" .. | .apply "-" .. | .apply "*" ..
  | .apply "storage.bytes_length" .. | .apply "abi.ceil32" .. | .apply "abi.dynamic_size" .. => true
  | _ => false

private def value (fold preserve : Bool) (q : Context) (e : EvmLang.High.Expr) (ok : admissible true limit e = true) :
    InputValue q e := Id.run do
  -- Guard exits can share a compact error constructor even across
  -- sites with different input buffers. Check them without specializing
  -- the constructor to a particular caller's memory.
  let fact := if fold then Fact.derive q 5 e else Fact.unknown q e
  if fold && !preserve && foldable e then
    if let some ⟨n,fixed⟩ := fact.info.word?.attach then
      if n.toNat < 65536 then
        return ⟨fact.info,.literal (.uint n),1,Prefix.pure ok (limit' := 0) rfl (by
          intro m x v pre hit
          have proof := fact.sound pre hit
          exact ⟨by rw [Info.known proof fixed]; rfl, pre,v,rfl,proof⟩)⟩
  return ⟨fact.info,e,0,Prefix.pure ok ok (fun _ _ _ pre hit => ⟨hit,pre,_,rfl,fact.sound pre hit⟩)⟩

private def input? (fold preserve : Bool) (q : Context) (e : EvmLang.High.Expr) : Option (InputValue q e) :=
  if ok : admissible true limit e then some (value fold preserve q e ok)
  else read? q e

structure Binding (q : Context) (n : Nat) (e : EvmLang.High.Expr) where
  next : Context
  output : EvmLang.High.Expr
  edits : Nat
  enter : ∀ {dead u v}, Tail dead next.holds u v →
    Tail dead q.holds (.bind false [some n] e u) (.bind false [some n] output v)

def binding? (fold preserve : Bool) (q : Context) (n : Nat) : (e : EvmLang.High.Expr) → Option (Binding q n e)
  | .meter fees e => do
    if fold && !preserve then
      if let some r := Sources.read? q n (.meter fees e) then
        return ⟨r.next,r.output,r.edits,r.valid⟩
    let v ← input? fold preserve q e
    return ⟨q.push n v.info,.meter (q.adjustFees (!fold || preserve) fees) v.output,v.edits,
      fun body => Tail.bind (Prefix.priced (fees := fees) (!fold || preserve) v.valid) Fact.bind body⟩
  | e => do
    let v ← input? fold preserve q e
    return ⟨q.push n v.info,v.output,v.edits,fun body => Tail.bind v.valid Fact.bind body⟩

end Decompiler.High.Track
