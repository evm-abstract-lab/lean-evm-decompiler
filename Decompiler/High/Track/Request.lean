import Batteries.Tactic.OpenPrivate
import Decompiler.High.Track.Params

/-!
Normalize *successful* CALL-family operands to the exact word order used
by the existing structured message proof. Keep the actual input and output
views available to both the forward and backward analyses.
-/
namespace Decompiler.High.Track.Transfer
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow
open EvmLang.Pure (Kind ScalarKind)
open private EvmLang.High.invoke EvmLang.High.operation EvmLang.High.nativeInputs from EvmLang.Native

private def signature : Message → List Kind
  | .call | .callcode => [.number,.number,.number,.view,.view]
  | .delegate | .staticCall => [.number,.number,.view,.view]

theorem enter (k : Message) : EntersPrimitive k.name := by intro d s env ks rev; cases k <;> rfl

private theorem typed {s vs out} (k : Message) (hit : native k.name vs s = some out) :
    vs.map ScalarKind = signature k := by
  have initial : native k.name vs s = EvmLang.High.invoke k.name vs s := by cases k <;> rfl
  have op : EvmLang.High.operation k.name = some k.op := by cases k <;> rfl
  have types : EvmLang.High.nativeInputs k.name k.op = signature k := by cases k <;> rfl
  rw [initial] at hit
  unfold EvmLang.High.invoke at hit
  simp only [bind,Option.bind_eq_some_iff] at hit
  obtain ⟨actual,found,_,tested,_⟩ := hit
  rw [op] at found
  cases found
  letI : LawfulBEq Kind := {
    eq_of_beq := by intro a b yes; cases a <;> cases b <;> first | rfl | contradiction
    rfl := by intro a; cases a <;> rfl }
  simp [guard,types] at tested
  exact tested.2.2.symm

private theorem number {v : Scalar} (ok : ScalarKind v = .number) : ∃ w, v = .uint w ∨ v = .sint w := by
  cases v <;> first | contradiction | exact ⟨_,.inl rfl⟩ | exact ⟨_,.inr rfl⟩

private theorem view {v : Scalar} (ok : ScalarKind v = .view) : ∃ p n, v = .view p n := by
  cases v <;> first | contradiction | exact ⟨_,_,rfl⟩

private theorem cons {vs : List Scalar} {a rest} (ok : vs.map ScalarKind = a::rest) :
    ∃ x xs, vs = x::xs ∧ ScalarKind x = a ∧ xs.map ScalarKind = rest := by
  cases vs with
  | nil => contradiction
  | cons x xs => exact ⟨_,_,rfl,List.cons.inj ok⟩

private def Normal (k : Message) (vs : List Scalar) : Prop :=
  ∃ a : Params, a.views vs ∧
    ∀ s, native k.name vs s = native k.name ((inputShape k.op).values (a.words k)) s

private theorem withValue {k : Message} {vs : List Scalar} (value : k = .call ∨ k = .callcode)
    (ok : vs.map ScalarKind = [.number,.number,.number,.view,.view]) : Normal k vs := by
  obtain ⟨_,_,rfl,a,rest⟩ := cons ok
  obtain ⟨_,_,rfl,b,rest⟩ := cons rest
  obtain ⟨_,_,rfl,c,rest⟩ := cons rest
  obtain ⟨_,_,rfl,d,rest⟩ := cons rest
  obtain ⟨_,tail,rfl,e,last⟩ := cons rest
  simp at last
  subst tail
  obtain ⟨i,n,rfl⟩ := view d
  obtain ⟨o,m,rfl⟩ := view e
  obtain ⟨g,gas⟩ := number a
  obtain ⟨t,target⟩ := number b
  obtain ⟨v,amount⟩ := number c
  refine ⟨⟨g,t,v,i,n,o,m⟩,rfl,?_⟩
  intro s
  rcases value with rfl|rfl <;> rcases gas with rfl|rfl <;> rcases target with rfl|rfl <;>
    rcases amount with rfl|rfl <;> rfl

private theorem withoutValue {k : Message} {vs : List Scalar} (value : k = .delegate ∨ k = .staticCall)
    (ok : vs.map ScalarKind = [.number,.number,.view,.view]) : Normal k vs := by
  obtain ⟨_,_,rfl,a,rest⟩ := cons ok
  obtain ⟨_,_,rfl,b,rest⟩ := cons rest
  obtain ⟨_,_,rfl,d,rest⟩ := cons rest
  obtain ⟨_,tail,rfl,e,last⟩ := cons rest
  simp at last
  subst tail
  obtain ⟨i,n,rfl⟩ := view d
  obtain ⟨o,m,rfl⟩ := view e
  obtain ⟨g,gas⟩ := number a
  obtain ⟨t,target⟩ := number b
  refine ⟨⟨g,t,0,i,n,o,m⟩,rfl,?_⟩
  intro s
  rcases value with rfl|rfl <;> rcases gas with rfl|rfl <;> rcases target with rfl|rfl <;> rfl

theorem normalize {vs s out} (k : Message) (hit : native k.name vs s = some out) :
    ∃ a : Params, a.views vs ∧
      ∀ s, native k.name vs s = native k.name ((inputShape k.op).values (a.words k)) s := by
  have ok := typed k hit
  cases k with
  | call => exact withValue (Or.inl rfl) ok
  | callcode => exact withValue (Or.inr rfl) ok
  | delegate => exact withoutValue (Or.inl rfl) ok
  | staticCall => exact withoutValue (Or.inr rfl) ok

end Decompiler.High.Track.Transfer
