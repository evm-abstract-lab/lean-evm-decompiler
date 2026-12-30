import Decompiler.High.Flow.Predicate
import Decompiler.High.Flow.Environment

/-!
An equality test and a minimum calldata length can form one dispatch
condition. Some compilers put the selector in the low four bytes of an
otherwise unknown word. The executable condition checks both the selector
and that word. Bytes above the copied record are never assumed to be zero.
-/
namespace Decompiler.High.Flow.SelectorGuard
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open DecompilerBase.Formal (Row)
open Dispatcher (Valid)

private theorem conjunction {d src s env a b u v} (r : Ready src s)
    (first : Bytes.Eval d s env a (.boolean u)) (second : Bytes.Eval d s env b (.boolean v)) :
    Bytes.Eval d s env (.andThen a b) (.boolean (u && v)) := by
  intro ks
  let f := Expr.literal (.boolean false)
  let k := Kont.choose b f
  have start : d.step (machine s env ks (.eval (.andThen a b))) =
      some (machine s env (k::ks) (.eval a),[]) := liveStep r rfl
  have choose : d.step (machine s env (k::ks) (.values [.boolean u])) =
      some (machine s env ks (.eval (if u then b else f)),[]) := liveStep r rfl
  apply (Silent.one start).then
  apply (first _).then
  apply (Silent.one choose).then
  cases u
  · exact Silent.one (liveStep r rfl)
  · exact second ks

private def equal (a b : Arg) := Expr.apply "==" [] [a.expr,b.expr]

private theorem equal_eval {src d s env a b x y} (r : Ready src s)
    (va : Arg.word env a = some x) (vb : Arg.word env b = some y) :
    Bytes.Eval d s env (equal a b) (.boolean (x == y)) := by
  intro ks
  have both : arguments env [a,b] = some [x,y] := by rw [arguments_cons,arguments_cons,va,vb]; rfl
  exact (primArgs (d := d) (ks := ks) r "==" both).then (Silent.one (liveStep r rfl))

private structure Comparison (a b : Arg) where
  test : Expr
  eval : ∀ {src d s env x y}, Ready src s → a.word env = some x → b.word env = some y →
    Bytes.Eval d s env test (.boolean (x == y))

private def comparison (a b : Arg) : Comparison a b :=
  match a,b with
  | .fragment id 32 low,.bounded name lo hi =>
    let word := Arg.fragment id 32 low
    let selector := Arg.bounded name lo hi
    let tag := UInt256.ofNat low
    if size : hi ≤ 2^32 then
      ⟨.andThen (equal selector (.literal tag)) (equal word (.literal tag)),by
        intro src d s env x y ready ax by'
        have same : (x == y) = ((y == tag) && (x == tag)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq,Bool.and_eq_true]
          constructor
          · intro eq
            subst x
            have fits := Nat.lt_of_lt_of_le (Arg.bounded_word.mp by').2.2 size
            have part := (Arg.fragment_word.mp ax).2
            rw [Nat.mod_eq_of_lt fits] at part
            have exactTag : y = tag := by
              unfold tag
              rw [← part]
              unfold UInt256.ofNat UInt256.toNat
              simp
            exact ⟨exactTag,exactTag⟩
          · rintro ⟨rfl,rfl⟩; rfl
        rw [same]
        exact conjunction ready (equal_eval ready by' (b := .literal tag) rfl)
          (equal_eval ready ax (b := .literal tag) rfl)⟩
    else ⟨equal word selector,fun r x y => equal_eval r x y⟩
  | a,b => ⟨equal a b,fun r x y => equal_eval r x y⟩

private def lengthTest (name : Nat) := Expr.apply ">" [] [.var name,.literal (.uint 3)]

private theorem size_eval {src d s env n length} (r : Ready src s)
    (read : Arg.word env (.local n) = some length) :
    Bytes.Eval d s env (lengthTest n) (.boolean (decide (length > (3 : UInt256)))) := by
  intro ks
  have both : arguments env [.local n,.literal 3] = some [length,3] := by rw [arguments_cons,read]; rfl
  exact (primArgs (d := d) (ks := ks) r ">" both).then (Silent.one (liveStep r rfl))

private def bit (b : Bool) : UInt256 := if b then 1 else 0

private theorem band (a b : Bool) : (bit a).land (bit b) = bit (a && b) := by
  cases a <;> cases b <;> rfl

private theorem eqBit (x y : UInt256) : x.eq y = bit (x == y) := by
  have eq : x.toNat = y.toNat ↔ x = y :=
    ⟨fun h => congrArg UInt256.mk (Fin.ext h),fun h => h ▸ rfl⟩
  simp only [UInt256.eq,eq,bit,beq_iff_eq]
  split <;> rfl

private def condition {src pc} (jump : Predicate.FlagBranch src pc) (n : Nat)
    (test yes no : Expr) : Expr :=
  prependFee (.fixed 3) (prependFee (.fixed 3)
    (jump.header (.andThen (lengthTest n) test) yes no))

/-- Execute GT and AND at their original prices. Only then is the
    pure, short-circuiting condition used to select a successor. -/
private theorem finish {src pc d s env ks ws cut flag n len test yes no}
    (gt : Valid src pc .GT none) (andOp : Valid src (pc+1) .AND none)
    (jump : Predicate.FlagBranch src (pc+1)) (r : Ready src s)
    (room : List.length ws + 3 ≤ 1024) (size : Arg.word env (.local n) = some len)
    (eval : ∀ t, Ready src t → Bytes.Eval d t env test (.boolean flag))
    (taken : ∀ t, Ready src t → Open d cut (raw t jump.addr ws) (machine t env ks (.eval yes)))
    (fall : ∀ t, Ready src t → Open d cut (raw t (jump.jumpPC+1) ws) (machine t env ks (.eval no))) :
    Open d cut (raw s pc (len::3::bit flag::ws))
      (machine s env ks (.eval (condition jump n test yes no))) := by
  let enough := decide (len > (3 : UInt256))
  have gtBit : len.gt 3 = bit enough := by simp [UInt256.gt,bit,enough]; rfl
  refine ZeroBranch.advance r gt (by change ws.length+1+1+1+1 ≤ 1024+2; omega)
    (fun _ _ => rfl) (pc+1) (bit enough::bit flag::ws) (fun _ => by rw [← gtBit]; rfl) ⟨0,.nil _⟩ ?_
  refine ZeroBranch.advance (r.deduct 3) andOp (by change ws.length+1+1+1 ≤ 1024+2; omega)
    (fun _ _ => rfl) (pc+1+1) (bit (enough && flag)::ws)
    (fun _ => by rw [← band]; rfl) ⟨0,.nil _⟩ ?_
  exact jump.opens (flag := enough && flag) ((r.deduct 3).deduct 3) (by omega)
    (fun t live => conjunction live (size_eval live size) (eval t live)) taken fall

private def sample (n : Nat) (body : Expr) :=
  Expr.bind false [some n] (.apply "evm.calldatasize" [] []) body

private theorem readSize {src pc d s env ks ws cut n body}
    (site : Valid src pc .CALLDATASIZE none) (room : List.length ws + 1 ≤ 1024) (r : Ready src s)
    (resume : ∀ t v, Ready src t → Open d cut (raw t (pc+1) (v::ws))
      (machine t ((n,.uint v)::env) (.pop 1::ks) (.eval body))) :
    Open d cut (raw s pc ws) (machine s env ks (.eval (sample n body))) := by
  let op := Read.calldatasize.rule
  obtain ⟨hi,values,es,call,top,events,state⟩ := op.mirror s pc [] ws r rfl
  let k := Kont.bind [some n] body
  have enter : d.step (machine s env ks (.eval (sample n body))) =
      some (machine s env (k::ks) (.eval (.apply op.name [] [])),[]) := liveStep r rfl
  have invoke := nativeStep (d := d) (env := env) (ks := k::ks) r op.enters call top
  have prepared : d.step (machine s env (k::ks) (.eval (.apply op.name [] []))) =
      some (machine s env (k::ks) (.args (.prim op.name []) [] []),[]) := liveStep r rfl
  have start := scopes prepared (show Segment (language d) _ es _ from ⟨0,Steps.one invoke⟩)
  have low := lowStep r (instruction (vs := ws) r site room)
  rw [instructionEvents r site] at low
  change operationEvents .CALLDATASIZE (raw s pc ws) (runOp .CALLDATASIZE (raw s pc ws) none) ++
    observeExit (runOp .CALLDATASIZE (raw s pc ws) none) = es at events
  rw [events] at low
  rcases state with done|⟨v,rfl,arrived,ready⟩
  · exact Open.join ⟨0,Steps.one low⟩ (scopes enter start) (Open.done done.1 done.2)
  · have bind : d.step (machine hi env (k::ks) (.values [.uint v])) =
        some (machine hi ((n,.uint v)::env) (.pop 1::ks) (.eval body),[]) := liveStep ready rfl
    change runOp .CALLDATASIZE (raw s pc ws) none = raw hi (pc+1) (v::ws) at arrived
    rw [arrived] at low
    exact Open.join ⟨0,Steps.one low⟩ (scopes enter start)
      (Open.before (ready.raw _ _).live bind (resume hi v ready))

private structure Sites (src : ByteArray) (pc : UInt256) where
  eq : Valid src pc .EQ none
  push : Valid src (pc+1) (.Push ⟨1⟩) (some (3,1))
  size : Valid src (pc+1+2) .CALLDATASIZE none
  gt : Valid src (pc+1+2+1) .GT none
  band : Valid src (pc+1+2+1+1) .AND none
  jump : Predicate.FlagBranch src (pc+1+2+1+1)

private def lift {src pc port} (sites : Sites src pc) (a b : Arg) (rest : List Arg)
    (room : rest.length+3 ≤ 1024) (n : Nat) (free : Fresh n (a::b::rest)) (safe : floor port ≤ n)
    (yes : Region src sites.jump.addr rest port) (no : Region src (sites.jump.jumpPC+1) rest port) :
    Region src pc (a::b::rest) port where
  body := meterFirst (.fixed 3) (meterFirst (.fixed 3)
    (sample n (condition sites.jump n (comparison a b).test yes.body no.body)))
  closes := by
    intro d s env ks vs r vals sc inside
    have original := vals
    rw [arguments_cons,arguments_cons] at vals
    cases ax : a.word env <;> simp [ax] at vals
    cases by' : b.word env <;> simp [by'] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i x y ws
    subst vs
    have cap : ws.length + 3 ≤ 1024 := argLength kept ▸ room
    refine enterValues r sc sites.eq (by change ws.length+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (pc+1) (bit (x == y)::ws) (fun _ _ => by rw [← eqBit]; rfl) ?_
    refine enterValues (r.deduct 3) sc sites.push (by change ws.length+1+1 ≤ 1024; omega)
      (fun _ _ => rfl) (pc+1+2) (3::bit (x == y)::ws) (fun _ _ => rfl) ?_
    apply readSize (ws := 3::bit (x == y)::ws) sites.size cap ((r.deduct 3).deduct 3)
    intro hi len ready
    let env' := (n,Scalar.uint len)::env
    have saved : arguments env' (a::b::rest) = some (x::y::ws) := (arguments_extend free).trans original
    have size : Arg.word env' (.local n) = some len := by simp [env',Arg.word,List.lookup]
    have scope := sc.push (.uint len) inside safe
    rw [arguments_cons,arguments_cons] at saved
    cases left : a.word env' <;> simp [left] at saved
    cases right : b.word env' <;> simp [right] at saved
    cases rest' : arguments env' rest <;> simp [rest'] at saved
    obtain ⟨rfl,rfl,rfl⟩ := saved
    exact finish sites.gt sites.band sites.jump ready cap size
      (fun _ live => (comparison a b).eval live left right)
      (fun t live => yes.closes d t _ _ _ live rest' sc scope)
      (fun t live => no.closes d t _ _ _ live rest' sc scope)

structure Plan (src : ByteArray) (pc : UInt256) (slots : List Arg) (port : Option Port) where
  addr : UInt256
  jumpPC : UInt256
  args : List Arg
  leading : List Row
  build : Region src addr args port → Region src (jumpPC+1) args port → Region src pc slots port

def recognize {src port} (graph : SourceInfo src) (pc : UInt256) (slots : List Arg)
    (n : Nat) (safe : floor port ≤ n) : Option (Plan src pc slots port) := do
  guard (src[pc.toNat+1]? == some 0x60 && src[pc.toNat+2]? == some 3)
  let jump ← Predicate.flagBranch? graph (pc+1+2+1+1)
  if h : Valid src pc .EQ none ∧ Valid src (pc+1) (.Push ⟨1⟩) (some (3,1)) ∧
      Valid src (pc+1+2) .CALLDATASIZE none ∧ Valid src (pc+1+2+1) .GT none ∧
      Valid src (pc+1+2+1+1) .AND none then
    let sites : Sites src pc := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,jump⟩
    match hs : slots with
    | a::b::rest =>
      guard (a.binding.isSome || b.binding.isSome)
      if valid : rest.length+3 ≤ 1024 ∧ Fresh n (a::b::rest) then
        let leading := sourceRow src (pc+1+2+1) .GT :: sourceRow src (pc+1+2+1+1) .AND :: jump.leading
        return ⟨jump.addr,jump.jumpPC,rest,leading,by
          rw [hs]
          exact lift sites a b rest valid.1 n valid.2 safe⟩
      else none
    | _ => none
  else none

end Decompiler.High.Flow.SelectorGuard
