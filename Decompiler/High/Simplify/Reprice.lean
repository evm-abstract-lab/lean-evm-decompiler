import Batteries.Tactic.OpenPrivate
import Decompiler.High.Simplify.Bill

namespace Decompiler.High.Simplify
open EvmLang EvmLang.High EvmSemantics EVM Flow
open private EvmLang.High.contextual from EvmLang.Resources

/-- Resolve both sides as options. An alias must also preserve a missing
    local or a value that the price operand cannot interpret. -/
private def Scope.repriceOperand? (q : Scope) : (a : Operand) →
    Option {b : Operand // ∀ {x y : Locals}, q.agree x y → a.resolve x = b.resolve y}
  | .const k => some ⟨.const k,fun _ => rfl⟩
  | .var n =>
    if seen : q.visible n then
      match eq : q.read n with
      | .var j => some ⟨.var j,fun h => by
          rw [Operand.resolve,h.read n seen,eq]; rfl⟩
      | .literal (.uint w) => some ⟨.const w.toNat,fun h => by
          rw [Operand.resolve,Operand.resolve,h.read n seen,eq]; rfl⟩
      | _ => none
    else none

/-- A branch reads its original local directly. Return and account ranges
    also consult the state when the ordinary quote is absent. -/
private def Scope.repriceFee? (q : Scope) : (f : Fee) →
    Option {g : Fee // ∀ {x y : Locals}, q.agree x y → ∀ s : State, charge x s f = charge y s g}
  | .fixed k => some ⟨.fixed k,fun _ _ => rfl⟩
  | .branch n yes no =>
    if keep : q.retains n then some ⟨.branch n yes no,fun h s => h.fee s keep⟩ else none
  | .amount a => do
    let ⟨a',ha⟩ ← q.repriceOperand? a
    return ⟨.amount a',fun h _ => by
      simp only [charge,Fee.quote,EvmLang.High.contextual,ha h]⟩
  | .exponent base a => do
    let ⟨a',ha⟩ ← q.repriceOperand? a
    return ⟨.exponent base a',fun h _ => by
      simp only [charge,Fee.quote,EvmLang.High.contextual,ha h]⟩
  | .memory base p n rate => do
    let ⟨p',hp⟩ ← q.repriceOperand? p
    let ⟨n',hn⟩ ← q.repriceOperand? n
    return ⟨.memory base p' n' rate,fun h _ => by
      simp only [charge,Fee.quote,EvmLang.High.contextual,hp h,hn h]⟩
  | .ranges base a b n rate => do
    let ⟨a',ha⟩ ← q.repriceOperand? a
    let ⟨b',hb⟩ ← q.repriceOperand? b
    let ⟨n',hn⟩ ← q.repriceOperand? n
    return ⟨.ranges base a' b' n' rate,fun h _ => by
      simp only [charge,Fee.quote,EvmLang.High.contextual,ha h,hb h,hn h]⟩
  | .returnRange base dst src n rate => do
    let ⟨dst',hd⟩ ← q.repriceOperand? dst
    let ⟨src',hs⟩ ← q.repriceOperand? src
    let ⟨n',hn⟩ ← q.repriceOperand? n
    return ⟨.returnRange base dst' src' n' rate,fun h _ => by
      simp only [charge,Fee.quote,EvmLang.High.contextual,hd h,hs h,hn h]⟩
  | .accountRange base owner dst n rate => do
    let ⟨owner',ho⟩ ← q.repriceOperand? owner
    let ⟨dst',hd⟩ ← q.repriceOperand? dst
    let ⟨n',hn⟩ ← q.repriceOperand? n
    return ⟨.accountRange base owner' dst' n' rate,fun h _ => by
      simp only [charge,Fee.quote,EvmLang.High.contextual,ho h,hd h,hn h]⟩

/-- Reuse an unchanged bill. Otherwise translate each fee in order and
    decline the whole rewrite if any operand cannot be represented. -/
def Scope.reprice? (q : Scope) (fs : List Fee) : Option {gs : List Fee // Bill q fs gs} :=
  if keep : fs.all q.keepFee then some ⟨fs,Bill.keep keep⟩ else go fs
where
  go : (fees : List Fee) → Option {gs : List Fee // Bill q fees gs}
    | [] => some ⟨[],.nil⟩
    | f::rest => do
      let ⟨g,paid⟩ ← q.repriceFee? f
      let ⟨gs,tail⟩ ← go rest
      return ⟨g::gs,.cons paid tail⟩

end Decompiler.High.Simplify
