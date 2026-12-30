import Decompiler.High.Track.CalldataRead

/-!
Retain a successful calldata sample and its pure projection through a
short lexical interval. Both original prices of the second pair are
preserved. Neither the projection nor a calldata operand is assumed
to be well typed or defined before its first successful evaluation.
-/
namespace Decompiler.High.Track.Decisions.CalldataRead
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

private abbrev E := EvmLang.High.Expr
private abbrev localBind (n : Nat) (e t : E) := EvmLang.High.Expr.bind false [some n] e t
private abbrev converted (op : String) (fields : List Field) (n : Nat) :=
  EvmLang.High.Expr.apply op fields [.var n]

variable {src : ByteArray} {d : Document} {s : State} {x : Locals} {i j n k : Nat}
  {e u v : E} {op : String} {fields : List Field} {w : Scalar} {q q' : Names}

private theorem projected (r : Ready src s) (single : unaryOutput op fields)
    (read : x.lookup n = some w) (ok : admissible true k e)
    (same : fetch s.memory x e = oneValue op fields [w]) :
    Returns src d s x (converted op fields n) e (fun _ val => oneValue op fields [w] = some val) := by
  intro a b next
  have shape : admissible true (n+1) (converted op fields n) = true := by
    simp [admissible,admissibleList,single]
  have before : fetch s.memory x (converted op fields n) = oneValue op fields [w] := by
    simp [fetch,readTerm,readTerms,read]
  apply evaluated r shape ok
  · intro val got
    exact same.trans (before.symm.trans got)
  intro val got
  exact next r rfl (before.symm.trans got)

private def Cross (key : Option Key) (e : E) : Prop :=
  ∀ ⦃src d s x⦄, Ready src s → Returns src d s x e e (fun t => Match t key)

private theorem crossNative {a : Option Read} (ok : EnvNative.Sample a e) : Cross (field a) e := by
  intro src d s x ready l r next
  apply ok ready
  intro t w live env result
  apply next live env
  intro k eq
  cases a with
  | none => contradiction
  | some a =>
    rw [field] at eq
    split at eq
    · cases eq; exact congrArg Scalar.uint (result a rfl)
    · contradiction

private def cross? : Nat → (e : E) → Option (Σ key : Option Key, PLift (Cross key e))
  | 0,_ => none
  | fuel+1,.meter _ e => do
    let ⟨key,h⟩ ← cross? fuel e
    return ⟨key,⟨fun _ _ _ _ r => Returns.priced r (fun next _ => h.down next)⟩⟩
  | _+1,e => do
    if ok : admissible true 1048576 e then
      return ⟨none,⟨by
        intro src d s x ready l r next
        apply evaluated ready ok ok (fun _ eq => eq)
        exact fun _ _ => next ready rfl (by simp [Match])⟩⟩
    let ⟨_,hit⟩ ← EnvNative.sample? e
    return ⟨_,⟨crossNative hit.down⟩⟩

/-- No binding in the interval shadows any name through the saved
    result. Every returning step must preserve the execution environment. -/
private def Passes (q q' : Names) (i : Nat) (wrap : E → E) : Prop :=
  ∀ ⦃src d s x ks l r⦄, Ready src s → Holds q s x →
    (∀ ⦃t y more⦄, Ready src t → Holds q' t y → t.executionEnv = s.executionEnv →
      (∀ m ≤ i, y.lookup m = x.lookup m) →
      Run d (machine t y more (.eval l)) (machine t y more (.eval r))) →
    Run d (machine s x ks (.eval (wrap l))) (machine s x ks (.eval (wrap r)))

private theorem prior {m n : Nat} (x : Locals) (w : Scalar) (small : m < n) :
    ((n,w)::x).lookup m = x.lookup m := by
  simp [List.lookup,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt small)]

private theorem throughBind {key : Option Key} {wrap : E → E} (large : i < j) (ok : Cross key e)
    (rest : Passes (push q j key) q' i wrap) :
    Passes q q' i (fun t => localBind j e (wrap t)) := by
  intro src d s x ks l r ready pre next
  apply Returns.bind ready (ok ready)
  intro t w live env fact
  apply rest live ((pre.keep env).add j fact)
  intro z y more active kept same agree
  exact next active kept (same.trans env)
    (fun m low => (agree m low).trans (prior _ _ (Nat.lt_of_le_of_lt low large)))

private structure Gap (q : Names) (i : Nat) (body : E) where
  next : Names
  rest : E
  count : Nat
  wrap : E → E
  shape : body = wrap rest
  passes : Passes q next i wrap

private def between (i : Nat) (needle : E) : Nat → (q : Names) → (body : E) → Option (Gap q i body)
  | 0,_,_ => none
  | fuel+1,q,.bind false [some j] a b => do
    if let .meter _ e := a then
      if e == needle then return ⟨q,.bind false [some j] a b,0,id,rfl,by
          intro _ _ _ _ _ _ _ r h next
          exact next r h rfl (fun _ _ => rfl)⟩
    if large : i < j then
      let ⟨key,ok⟩ ← cross? 4 a
      let part ← between i needle fuel (push q j key) b
      return ⟨part.next,part.rest,part.count + 1,fun t => localBind j a (part.wrap t),
        congrArg (localBind j a) part.shape,throughBind large ok.down part.passes⟩
    else none
  | _,_,_ => none

private theorem unknown (h : Holds q s x) (n : Nat) (w : Scalar) :
    Holds (push q n none) s ((n,w)::x) := h.add n (by simp [Match])

private theorem here (n : Nat) (w : Scalar) (x : Locals) :
    ((n,w)::x).lookup n = some w := by simp [List.lookup]

private abbrev after (q : Names) (n i : Nat) := push (push q n none) i none

private abbrev loadTerm (name : String) (args : List E) :=
  EvmLang.High.Expr.apply name [] args

/-- The first conversion can itself stick. Obtain its result from a
    successful evaluation before identifying the second projection. -/
private theorem reuse {name : String} {args : List E} {fs gs hs more : List Fee} {wrap : E → E}
    (allowedOp : allowed name args) (inputs : simpleList n args) (single : unaryOutput op fields)
    (inc : n < i) (fresh : i < j) (bridge : Passes (after q n i) q' i wrap)
    (tail : Safe (after q' j k) u v) :
    Safe q
      (localBind n (.meter fs (loadTerm name args)) <|
        localBind i (.meter gs (converted op fields n)) <| wrap <|
          localBind j (.meter hs (loadTerm name args)) <|
            localBind k (.meter more (converted op fields j)) u)
      (localBind n (.meter fs (loadTerm name args)) <|
        localBind i (.meter gs (converted op fields n)) <| wrap <|
          localBind j (.meter (hs ++ [.fixed 3]) (.var n)) <|
            localBind k (.meter more (.var i)) v) := by
  intro src d s x ks ready pre
  apply Returns.bind ready (Returns.priced ready (fun live _ => first live allowedOp inputs))
  intro a raw ra ea held
  have aNames := unknown (pre.keep ea) n raw
  apply Returns.bind ra (Returns.priced (Q := fun _ out => oneValue op fields [raw] = some out) ra ?_)
  · intro b value rb eb got
    apply bridge rb (unknown (aNames.keep eb) i value)
    intro c y more rc h ec names
    have eq := held.keep (y := y) (t := c) inputs (ec.trans eb) (by
      intro m low
      rw [names m (Nat.le_of_lt (Nat.lt_trans low inc)),prior _ _ (Nat.lt_trans low inc),prior _ _ low])
    have rawRead : y.lookup n = some raw := by
      rw [names n (Nat.le_of_lt inc),prior _ _ inc,here]
    apply Returns.bind rc (prepaid rc allowedOp inputs eq rawRead)
    intro f same rf ef saved
    subst same
    apply Returns.bind rf (Returns.priced (Q := fun _ out => oneValue op fields [raw] = some out) rf ?_)
    · intro z last rz ez _
      exact tail rz (unknown ((unknown (h.keep ef) j raw).keep ez) k last)
    intro t rt _
    exact projected (k := i+1) rt single (here j raw y) (by simp [admissible]) (by
      change ((j,raw)::y).lookup i = _
      rw [prior _ _ fresh,names i (Nat.le_refl _),here,got])
  intro t rt _
  exact projected (k := n+1) rt single (here n raw x) (by simp [admissible,admissibleList,single]) (by
    simp [fetch,readTerm,readTerms])

structure Plan (q : Names) (src : EvmLang.High.Expr) where
  next : Names
  tail : EvmLang.High.Expr
  start : List Fee
  distance : Nat
  later : List Fee
  wrap : EvmLang.High.Expr → EvmLang.High.Expr
  valid : ∀ {v}, Safe next tail v → Safe q src (wrap v)

/-- Compare actual operands and the entire conversion, including the
    width arguments. Limit the search to a short straight-line interval. -/
def plan? (q : Names) (ns : List (Option Nat)) (rhs rest : EvmLang.High.Expr) :
    Option (Plan q (.bind false ns rhs rest)) :=
  match (generalizing := true) ns,rhs,rest with
  | [some n], .meter fs (.apply name [] args),
    .bind false [some i] (.meter gs (.apply op fields [.var src])) body => do
    if ok : allowed name args ∧ simpleList n args then
      if fresh : n = src ∧ n < i ∧ unaryOutput op fields then
        let gap ← between i (loadTerm name args) 6 (after q n i) body
        match result : gap.rest with
        | .bind false [some j] (.meter hs second)
          (.bind false [some k] (.meter extra proj) tail) =>
          guard (hs.length < 128)
          if exactPair : i < j ∧ second = loadTerm name args ∧ proj = converted op fields j then
            return ⟨after gap.next j k,tail,fs,gap.count + 2,hs,fun t =>
              localBind n (.meter fs (loadTerm name args)) <|
              localBind i (.meter gs (converted op fields n)) <| gap.wrap <|
              localBind j (.meter (hs ++ [.fixed 3]) (.var n)) <|
              localBind k (.meter extra (.var i)) t,by
              intro v kept
              have same := gap.shape.trans (congrArg gap.wrap result)
              rw [exactPair.2.1,exactPair.2.2] at same
              rw [← fresh.1]
              conv => arg 2; arg 4; arg 4; rw [same]
              exact reuse ok.1 ok.2 fresh.2.2 fresh.2.1 exactPair.1 gap.passes kept⟩
          else none
        | _ => none
      else none
    else none
  | _,_,_ => none

end Decompiler.High.Track.Decisions.CalldataRead
