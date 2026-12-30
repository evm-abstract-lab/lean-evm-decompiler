import Decompiler.High.Flow.Effects
import Decompiler.High.Flow.ZeroBranch
import Decompiler.High.Flow.ByteValues

/-!
Recover ABI word positions without presuming an ABI-conformant caller.
The language read and source CALLDATALOAD use the same offset, gas and
right padding. Scale and addition each keep their own failure point.
-/
namespace Decompiler.High.Flow.Calldata
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

private theorem read {src pc s d env ks rest ws port id}
    (site : Valid src pc .CALLDATALOAD none) (r : Ready src s)
    (kept : arguments env rest = some ws) (room : rest.length + 1 ≤ 1024)
    (fresh : Fresh id rest) (safe : floor port ≤ id) (tail : Region src (pc+1) (.local id::rest) port)
    (scope : Scope src port d) (inside : scope.valid env ks)
    (pos : UInt256) (name : String) (enters : EntersPrimitive name)
    (args : List Arg) (inputs : List UInt256) (vals : arguments env args = some inputs)
    (same : native name (inputs.map Scalar.uint) s = native "evm.calldataload" [.uint pos] s) :
    Open d scope.cut (raw s pc (pos::ws))
      (machine s env (.bind [some id] tail.body::ks) (.eval (.apply name [] (args.map Arg.expr)))) := by
  let k := Kont.bind [some id] tail.body
  have size : ws.length+1 ≤ 1024 := argLength kept ▸ room
  obtain ⟨hi,values,es,call,top,events,stop⟩ :=
    (Effect.rule .calldataload).mirror s pc [pos] ws r rfl
  have use := nativeStep (d := d) (env := env) (ks := k::ks) r enters (same.trans call) top
  have start := (primArgs (d := d) (ks := k::ks) r name vals).finish
    (show Segment (language d) _ es _ from ⟨0,Steps.one use⟩)
  have fits : (pos::ws).length + Operation.CALLDATALOAD.pushArity ≤
      1024 + Operation.CALLDATALOAD.popArity := by change ws.length+1+1 ≤ 1024+1; omega
  have low := lowStep r (instruction r site fits)
  rw [instructionEvents r site] at low
  change operationEvents .CALLDATALOAD (raw s pc (pos::ws)) (runOp .CALLDATALOAD (raw s pc (pos::ws)) none)
      ++ observeExit (runOp .CALLDATALOAD (raw s pc (pos::ws)) none) = es at events
  rw [events] at low
  rcases stop with done | ⟨v,rfl,arrived,r'⟩
  · exact Open.join ⟨0,Steps.one low⟩ start (Open.done done.1 done.2)
  · have bind : d.step (machine hi env (k::ks) (.values [.uint v])) =
        some (machine hi ((id,.uint v)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep r' rfl
    change runOp .CALLDATALOAD (raw s pc (pos::ws)) none = raw hi (pc+1) (v::ws) at arrived
    rw [arrived] at low
    exact Open.join ⟨0,Steps.one low⟩ start
      (Open.before (r'.raw (pc+1) _).live bind
        (tail.closes d hi _ _ _ r' (pushLocal fresh kept) scope (scope.push (.uint v) inside safe)))

def head {src pc port id} (index : UInt256) (rest : List Arg) (site : Valid src pc .CALLDATALOAD none)
    (bounded : 4+32*index.toNat < UInt256.size) (room : rest.length+1 ≤ 1024)
    (fresh : Fresh id rest) (safe : floor port ≤ id) (tail : Region src (pc+1) (.local id::rest) port) :
    Region src pc (.literal (.ofNat (4+32*index.toNat))::rest) port where
  body := .bind false [some id] (.apply "abi.head" [] [.literal (.uint index)]) tail.body
  closes := by
    intro d s env ks vs r vals scope inside
    let pos := UInt256.ofNat (4+32*index.toNat)
    rw [arguments_cons] at vals
    cases vr : arguments env rest <;> simp [vr,Arg.word] at vals
    subst vs
    exact Open.before (r.raw pc _).live (liveStep r rfl)
      (read site r vr room fresh safe tail scope inside pos "abi.head" (by intro _ _ _ _ _; rfl)
        [.literal index] [index] rfl (head_read s index bounded))

private theorem addFlip (a b : UInt256) : a + b = b + a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat + b.toNat) % UInt256.size = (b.toNat + a.toNat) % UInt256.size
  rw [Nat.add_comm]

private theorem mulFlip (a b : UInt256) : a * b = b * a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat * b.toNat) % UInt256.size = (b.toNat * a.toNat) % UInt256.size
  rw [Nat.mul_comm]

def pair {α : Type} (flip : Bool) (a b : α) : List α := if flip then [b,a] else [a,b]

private theorem readPair {a b env vs rest flip}
    (h : arguments env (pair flip a b ++ rest) = some vs) :
    ∃ x y ws, a.word env = some x ∧ b.word env = some y ∧
      arguments env rest = some ws ∧ vs = pair flip x y ++ ws := by
  cases flip <;> simp only [pair, ite_false, Bool.false_eq_true, ite_true, List.cons_append,
    List.nil_append, arguments_cons] at h <;>
    cases av : a.word env <;> cases bv : b.word env <;> cases rv : arguments env rest <;>
    simp [av,bv,rv] at h <;> subst vs <;> exact ⟨_,_,_,rfl,rfl,rfl,rfl⟩

def field {src pc port id} (base : Arg) (index : UInt256) (rest : List Arg)
    (flip : Bool) (add : Valid src pc .ADD none) (load : Valid src (pc+1) .CALLDATALOAD none)
    (room : rest.length+2 ≤ 1024) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src (pc+1+1) (.local id::rest) port) :
    Region src pc (pair flip (.literal (32*index)) base ++ rest) port where
  body := .bind false [some id] (prependFee (.fixed 3) (.apply "abi.field" []
    [base.expr,.literal (.uint index)])) tail.body
  closes := by
    intro d s env ks vs r vals scope inside
    obtain ⟨delta,start,ws,off,vb,vr,rfl⟩ := readPair vals
    have eq : 32*index = delta := Option.some.inj off
    subst delta
    have size : ws.length+2 ≤ 1024 := argLength vr ▸ room
    have args : arguments env [base,.literal index] = some [start,index] := by rw [arguments_cons,vb]; rfl
    have run := read load (r.deduct 3) vr (by omega) fresh safe tail scope inside (32*index+start)
      "abi.field" (by intro _ _ _ _ _; rfl) [base,.literal index] [start,index] args (field_read _ _ _)
    have enter : d.step (machine s env ks (.eval (.bind false [some id]
        (prependFee (.fixed 3) (.apply "abi.field" [] [base.expr,.literal (.uint index)])) tail.body))) =
        some (machine s env (.bind [some id] tail.body::ks)
          (.eval (prependFee (.fixed 3) (.apply "abi.field" [] [base.expr,.literal (.uint index)]))),[]) :=
      liveStep r rfl
    refine Open.before (r.raw pc _).live enter ?_
    refine ZeroBranch.advance r add (by cases flip <;> change ws.length+1+1+1 ≤ 1024+2 <;> omega)
      (fun _ _ => rfl) (pc+1) ((32*index+start)::ws) ?_ ⟨0,.nil _⟩ run
    intro paid
    cases flip
    · rfl
    · rw [addFlip (32*index) start]; rfl

def element {src pc port id} (base index : Arg) (rest : List Arg) (flip : Bool)
    (mul : Valid src pc .MUL none) (add : Valid src (pc+1) .ADD none)
    (load : Valid src (pc+1+1) .CALLDATALOAD none)
    (room : rest.length+3 ≤ 1024) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src (pc+1+1+1) (.local id::rest) port) :
    Region src pc (pair flip (.literal 32) index ++ base::rest) port where
  body := .bind false [some id] (prependFee (.fixed 5) (prependFee (.fixed 3)
    (.apply "abi.element" [] [base.expr,index.expr]))) tail.body
  closes := by
    intro d s env ks vs r vals scope inside
    obtain ⟨width,i,remaining,w,vi,vb,rfl⟩ := readPair vals
    have eq : (32 : UInt256) = width := Option.some.inj w
    subst width
    rw [arguments_cons] at vb
    cases br : base.word env <;> simp [br] at vb
    cases vr : arguments env rest <;> simp [vr] at vb
    rename_i start ws
    subst remaining
    have size : ws.length+3 ≤ 1024 := argLength vr ▸ room
    have args : arguments env [base,index] = some [start,i] := by rw [arguments_cons,arguments_cons,br,vi]; rfl
    have run := read load ((r.deduct 5).deduct 3) vr (by omega) fresh safe tail scope inside (32*i+start)
      "abi.element" (by intro _ _ _ _ _; rfl) [base,index] [start,i] args (element_read _ _ _)
    let op := Expr.apply "abi.element" [] [base.expr,index.expr]
    let charged := prependFee (.fixed 5) (prependFee (.fixed 3) op)
    have enter : d.step (machine s env ks (.eval (.bind false [some id] charged tail.body))) =
        some (machine s env (.bind [some id] tail.body::ks) (.eval charged),[]) := liveStep r rfl
    refine Open.before (r.raw pc _).live enter ?_
    refine ZeroBranch.advance r mul (by cases flip <;> change ws.length+1+1+1+1 ≤ 1024+2 <;> omega)
      (fun _ _ => rfl) (pc+1) (32*i::start::ws) ?_ ⟨0,.nil _⟩ ?_
    · intro paid; cases flip
      · rfl
      · rw [mulFlip 32 i]; rfl
    · exact ZeroBranch.advance (r.deduct 5) add (by change ws.length+1+1+1 ≤ 1024+2; omega)
        (fun _ _ => rfl) (pc+1+1) ((32*i+start)::ws) (fun _ => rfl) ⟨0,.nil _⟩ run

structure Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (id : Nat) where
  atLoad : UInt256
  rest : List Arg
  arithmetic : List DecompilerBase.Formal.Row
  lift : ∀ {port}, floor port ≤ id → Region src (atLoad+1) (.local id::rest) port → Region src pc slots port

private def indexed? (src : ByteArray) (pc : UInt256) (slots : List Arg) (id : Nat)
    (scale index base : Arg) (rest : List Arg) (flip : Bool) :
    Option (Plan src pc slots id) := do
  guard (scale == .literal 32 && (index.binding.isSome || base.binding.isSome))
  if ok : slots = pair flip (.literal 32) index ++ base::rest ∧ rest.length+3 ≤ 1024 ∧ Fresh id rest ∧
      Valid src pc .MUL none ∧ Valid src (pc+1) .ADD none ∧ Valid src (pc+1+1) .CALLDATALOAD none then
    let ⟨eq,room,free,mul,add,load⟩ := ok
    return ⟨pc+1+1,rest,[sourceRow src pc .MUL, sourceRow src (pc+1) .ADD],
      fun safe t => eq ▸ element base index rest flip mul add load room free safe t⟩
  else none

private def field? (src : ByteArray) (pc : UInt256) (slots : List Arg) (id : Nat)
    (offset base : Arg) (rest : List Arg) (flip : Bool) : Option (Plan src pc slots id) := do
  let .literal delta := offset | none
  guard (base.binding.isSome && delta.toNat > 0 && delta.toNat % 32 == 0)
  let index := UInt256.ofNat (delta.toNat / 32)
  if ok : slots = pair flip (.literal (32*index)) base ++ rest ∧ rest.length+2 ≤ 1024 ∧
      Fresh id rest ∧ Valid src pc .ADD none ∧ Valid src (pc+1) .CALLDATALOAD none then
    let ⟨eq,room,free,add,load⟩ := ok
    return ⟨pc+1,rest,[sourceRow src pc .ADD],fun safe t => eq ▸ field base index rest flip add load room free safe t⟩
  else none

/-- Only select a layout that reconstitutes the original byte offset.
    Unaligned, dynamic and selector-overlapping reads retain their own rule. -/
def recognize (src : ByteArray) (pc : UInt256) (op : Operation) (slots : List Arg) (id : Nat) :
    Option (Plan src pc slots id) := do
  match op with
  | .CALLDATALOAD =>
    let .literal pos::rest := slots | none
    guard (pos.toNat ≥ 4 && (pos.toNat-4) % 32 == 0)
    let i := UInt256.ofNat ((pos.toNat-4)/32)
    if ok : slots = .literal (.ofNat (4+32*i.toNat))::rest ∧ 4+32*i.toNat < UInt256.size ∧
        rest.length+1 ≤ 1024 ∧ Fresh id rest ∧ Valid src pc .CALLDATALOAD none then
      let ⟨eq,bound,room,free,load⟩ := ok
      return ⟨pc,rest,[],fun safe t => eq ▸ head i rest load bound room free safe t⟩
    else none
  | .ADD =>
    guard (src[pc.toNat+1]? == some 0x35)
    let a::b::rest := slots | none
    field? src pc slots id a b rest false <|> field? src pc slots id b a rest true
  | .MUL =>
    guard (src[pc.toNat+1]? == some 0x01 && src[pc.toNat+2]? == some 0x35)
    let a::b::base::rest := slots | none
    indexed? src pc slots id a b base rest false <|> indexed? src pc slots id b a base rest true
  | _ => none

end Decompiler.High.Flow.Calldata
