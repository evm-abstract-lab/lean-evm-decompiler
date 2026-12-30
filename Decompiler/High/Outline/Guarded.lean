import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.Selection

/-!
A decision with two ordered failure exits. The initial charge stays at
each caller. The decision returns the original three values, or a
triple statically known to fail the final check in the caller.
The separate byte function runs only in a failing caller.
-/
namespace Decompiler.High.Outline.Guarded
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

structure Failure where
  lines : List Line
  prices : List Fee
  bytes : Expr

def Failure.source (p : Failure) :=
  block p.lines (Meters p.prices (.apply "revert" [] [p.bytes]))

private structure Priced (e : Expr) where
  fees : List Fee
  value : Expr
  same : Meters fees value = e

private def priced? : (e : Expr) → Option (Priced e)
  | .meter [] _ => none
  | .meter (f::fs) e => some ⟨f::fs,e,rfl⟩
  | e => some ⟨[],e,rfl⟩

/-- Recover a bounded list of immutable bindings with a witness for
    each layer. No deep comparison of rebuilt payloads at each call. -/
private def failure? : Nat → (e : Expr) → Option {p : Failure // p.source = e}
  | 0,_ => none
  | fuel+1,.bind false [some i] a b => do
    let ⟨fs,v,h⟩ ← priced? a
    let ⟨p,rest⟩ ← failure? fuel b
    return ⟨{p with lines := ⟨some i,fs,v⟩::p.lines},by
      change Expr.bind false [some i] (Meters fs v) p.source = _
      rw [h,rest]⟩
  | _+1,e => do
    let ⟨fs,.apply "revert" [] [arg],h⟩ ← priced? e | none
    return ⟨⟨[],fs,arg⟩,h⟩

structure Slots where
  a : Nat
  b : Nat
  flag : Option Nat

def Slots.names (p : Slots) := [some p.a,some p.b,p.flag]

def Slots.ids (p : Slots) := p.a::p.b::p.flag.toList

def Slots.values (p : Slots) (a b c : Scalar) : Locals :=
  (p.a,a)::(p.b,b)::(p.flag.toList.map (·,c))

structure Site where
  prefixFees : List Fee
  before : Expr
  first : Failure
  slots : Slots
  decision : Expr
  suffixFees : List Fee
  after : Expr
  second : Failure

def Site.left (p : Site) := Expr.branch p.before (.literal .unit) p.first.source
def Site.right (p : Site) := Expr.branch p.after (.literal .unit) p.second.source
def Site.front (p : Site) := Meters p.prefixFees p.left
def Site.back (p : Site) := Meters p.suffixFees p.right
def Site.resume (p : Site) (u : Expr) := Expr.seq p.back u
def Site.middle (p : Site) (u : Expr) := Expr.bind false p.slots.names p.decision (p.resume u)
def Site.source (p : Site) (u : Expr) := Expr.seq p.front (p.middle u)

/-- Exactly the three outer statements plus the price-carrying bindings
    in both payloads. Restrict the middle to an un-nested decision. -/
def Site.span (p : Site) := p.first.lines.length + p.second.lines.length + 3

def parse? (front : Expr) : (names : List (Option Nat)) → (middle back : Expr) →
    Option {p : Site // ∀ u, p.source u = .seq front (.bind false names middle (.seq back u))}
  | [some a,some b,k],middle,back => do
    let ⟨fs,.branch test (.literal .unit) fail,h⟩ ← priced? front | none
    let ⟨_,.branch _ yes no,_⟩ ← priced? middle | none
    let ⟨_,.tuple [_,_,.literal (.boolean _)],_⟩ ← priced? yes | none
    let ⟨_,.tuple [_,_,.literal (.boolean _)],_⟩ ← priced? no | none
    let ⟨gs,.branch check (.literal .unit) other,j⟩ ← priced? back | none
    let ⟨one,w⟩ ← failure? 17 fail
    let ⟨two,z⟩ ← failure? 17 other
    return ⟨⟨fs,test,one,⟨a,b,k⟩,middle,gs,check,two⟩,by
      intro u
      change Expr.seq (Meters fs (.branch test (.literal .unit) one.source))
        (.bind false [some a,some b,k] middle
          (.seq (Meters gs (.branch check (.literal .unit) two.source)) u)) = _
      rw [w,h,z,j]⟩
  | _,_,_ => none

/-- Arguments zero and one of the error builder are the byte snapshot
    and the failure selector. No other caller variable is available. -/
def root : Names := ⟨[],0,2,true⟩

structure Payload (p : Failure) where
  generated : Body root p.lines
  pure : writes p.lines = false
  fees : List Fee
  paid : Prices generated.finalNames p.prices fees
  value : Value generated.finalNames p.bytes

def payload? (p : Failure) : Option (Payload p) := do
  let generated ← lower root p.lines
  if pure : writes p.lines = false then
    let ⟨fees,paid⟩ ← liftPrices generated.finalNames p.prices
    return ⟨generated,pure,fees,paid,← liftValue generated.finalNames p.bytes⟩
  else none

def Payload.body {p} (z : Payload p) := block z.generated.lines (Meters z.fees z.value.term)

/-- The final check can depend on either word produced by the decision.
    Its lexical inputs are separate from the decision's own captures. -/
def afterNames (p : Slots) (n : Nat) : Names :=
  ⟨[(p.a,n),(p.b,n+1)],0,n+3,false⟩

def localWords (n : Nat) (a b flag : Scalar) : Locals := [(n,a),(n+1,b),(n+2,flag)]

private def small : Expr → Bool
  | .var _ | .literal (.uint _) | .apply "cast" [.address] [.var _] => true
  | _ => false

/-- Both tests remain visible at the call site. Limit the extra work
    on failing paths to small, fixed-size comparisons. -/
private def comparison : Expr → Bool
  | .apply "!=" [] [a,b] => small a && small b
  | _ => false

def zeroes (n : Nat) := localWords n (.uint 0) (.uint 0) (.boolean false)

structure Compiled (p : Site) (ns : List Nat) where
  front : Term false (scalarNames ns) p.before
  first : Payload p.first
  middle : Expr
  chosen : Selection.Leaf false (scalarNames ns) p.decision middle
  suffixFees : List Fee
  bill : Prices (afterNames p.slots ns.length) p.suffixFees suffixFees
  back : Term false (afterNames p.slots ns.length) p.after
  rejects : compute (zeroes ns.length) back.term = some (.boolean false)
  second : Payload p.second

def compile (p : Site) (ns : List Nat) : Option (Compiled p ns) := do
  guard (comparison p.before && comparison p.after)
  let test ← term false (scalarNames ns) p.before
  let first ← payload? p.first
  let ⟨value,choice⟩ ← Selection.leaf false (scalarNames ns) p.decision
  let ⟨fees,paid⟩ ← liftPrices (afterNames p.slots ns.length) p.suffixFees
  let check ← term false (afterNames p.slots ns.length) p.after
  if rejects : compute (zeroes ns.length) check.term = some (.boolean false) then
    return ⟨test,first,value,choice,fees,paid,check,rejects,← payload? p.second⟩
  else none

def fallback := Expr.tuple [.literal (.uint 0),.literal (.uint 0),.literal (.boolean false)]

def outNames (n : Nat) := [some n,some (n+1),some (n+2)]

namespace Compiled
variable {p : Site} {ns : List Nat}

def output (_ : Compiled p ns) := Expr.tuple [.var ns.length,.var (ns.length+1),.var (ns.length+2)]

def last (c : Compiled p ns) := Meters c.suffixFees c.output

def decide (c : Compiled p ns) := Expr.bind false (outNames ns.length) c.middle c.last

def gate (c : Compiled p ns) (id : Nat) : Func :=
  ⟨id,(List.range' 0 ns.length).map (·,.number),[.number,.number,.boolean],
    .branch c.front.term c.decide fallback⟩

def errors (c : Compiled p ns) (id : Nat) : Func :=
  ⟨id,[(0,.bytes),(1,.boolean)],[.bytes],.branch (.var 1) c.second.body c.first.body⟩

end Compiled

def Slots.next (slots : Slots) (q : Scope) := ScopeAfter q slots.ids slots.ids

def Site.call (p : Site) (err : Nat) := Expr.invoke err [.buffer,p.before]
def Site.reject (p : Site) (err : Nat) := Expr.apply "revert" [] [p.call err]
def Site.check (p : Site) (err : Nat) (v : Expr) :=
  Expr.seq (.orElse p.after (p.reject err)) v

def Site.bind (p : Site) (err : Nat) (v : Expr) :=
  Kont.bind p.slots.names (p.check err v)

def Site.use (p : Site) (gate err n : Nat) (ns : List Nat) (v : Expr) :=
  Expr.bind false p.slots.names (Outline.call gate p.prefixFees (.var n) ns)
    (p.check err v)

end Decompiler.High.Outline.Guarded
