import Decompiler.High.Track.Values

/-!
Recover an unsigned result without evaluating the operands. The high
language groups signed and unsigned words under the same numeric kind,
so the input signature alone cannot certify the result constructor.
-/
namespace Decompiler.High.Track.Fact
open EvmLang EvmLang.High EvmSemantics Simplify
open EvmLang.Pure (ScalarKind)
open private one two from Decompiler.High.Track.Values

private theorem inputs {op fs vs v ks}
    (signature : (pureTypes op fs).map Prod.fst = some ks)
    (hit : oneValue op fs vs = some v) : vs.map ScalarKind = ks := by
  unfold oneValue at hit
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp hit
  rw [pureValues_typed ok] at signature
  exact Option.some.inj signature

private theorem number {v : Scalar} (h : ScalarKind v = .number) :
    ∃ n, v = .uint n ∨ v = .sint n := by
  cases v <;> first | contradiction | exact ⟨_,.inl rfl⟩ | exact ⟨_,.inr rfl⟩

private def numericPair (q : Context) {op : String} (a b : Expr)
    (signature : (pureTypes op []).map Prod.fst = some [.number,.number])
    (result : ∀ x y, ∃ w,
      oneValue op [] [.uint x,.uint y] = some (.uint w) ∧
      oneValue op [] [.uint x,.sint y] = some (.uint w) ∧
      oneValue op [] [.sint x,.uint y] = some (.uint w) ∧
      oneValue op [] [.sint x,.sint y] = some (.uint w)) :
    Fact q (.apply op [] [a,b]) := ⟨.unsigned,by
  intro m env v _ h
  obtain ⟨i,j,_,_,hit⟩ := two h
  obtain ⟨left,tail⟩ := List.cons.inj (inputs signature hit)
  obtain ⟨x,rfl|rfl⟩ := number left <;> obtain ⟨y,rfl|rfl⟩ := number (List.cons.inj tail).1
  all_goals
    obtain ⟨w,uu,us,su,ss⟩ := result x y
    exact ⟨w,Option.some.inj (hit.symm.trans (by assumption))⟩⟩

/-- Fallback when exact folding misses. Signed EVM comparisons return
    words, while the ordinary comparison operators return booleans. -/
def scalarResult (q : Context) (op : String) (a b : Expr) : Fact q (.apply op [] [a,b]) :=
  match op with
  | "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"
  | "evm.exp" | "evm.byte" | "evm.sdiv" | "evm.smod" | "evm.sar"
  | "evm.slt" | "evm.sgt" | "evm.signextend"
  | "slot.offset" | "slot.array" | "slot.mapping" =>
    numericPair q a b rfl (fun _ _ => ⟨_,rfl,rfl,rfl,rfl⟩)
  | _ => unknown _ _

private def unaryWord (q : Context) {op : String} {fs : List Field} (a : Expr)
    (result : ∀ {i v}, oneValue op fs [i] = some v → ∃ w, v = .uint w) :
    Fact q (.apply op fs [a]) := ⟨.unsigned,by
  intro m env v _ h
  obtain ⟨_,_,hit⟩ := one h
  exact result hit⟩

/-- A signed cast produces a signed scalar. Only unsigned widths and
    the address cast can be used here. -/
def unaryResult (q : Context) (op : String) (fs : List Field) (a : Expr) :
    Fact q (.apply op fs [a]) :=
  match op,fs with
  | "bool.word", [] | "evm.iszero", [] | "evm.not", [] | "evm.clz", []
  | "abi.ceil32", [] | "abi.dynamic_size", [] | "storage.bytes_length", []
  | "cast", [.address] =>
    unaryWord q a (by
      intro i v hit
      cases i <;> first | contradiction | exact ⟨_,(Option.some.inj hit).symm⟩)
  | "cast", [.uint n] =>
    if valid : 0 < n ∧ n ≤ 256 then
      unaryWord q a (by
        intro i v hit
        conv at hit => lhs; unfold oneValue; arg 1; unfold pureValues valueEval; arg 1; whnf
        simp only [valid.1,valid.2,decide_true,Bool.and_self] at hit
        cases i <;> first | contradiction | exact ⟨_,(Option.some.inj hit).symm⟩)
    else unknown _ _
  | _,_ => unknown _ _

end Decompiler.High.Track.Fact
