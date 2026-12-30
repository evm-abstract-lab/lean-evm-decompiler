import Decompiler.High.Track.CalldataPair
import Decompiler.High.Track.ReplyRead
import Decompiler.High.Track.EnvOffset
import Decompiler.High.Track.ExternalCopy
import Decompiler.High.Track.EnvWrite
import Decompiler.High.Track.EnvSlots
import Decompiler.High.Track.EnvChoices
import Decompiler.High.Track.EnvClosed
import Decompiler.High.Track.EnvMessage
import Decompiler.High.Track.Facts

/-!
Evaluate proven tests on the structured tree, before lexical simplification.
A surviving arm can bind a word that decides a later branch. A repeated
immutable getter can also reuse a live local. All fees on the executable
path stay in place, including each replaced getter’s original gas test.
-/
namespace Decompiler.High.Track.Decisions
open DecompilerBase.Structured EvmLang EvmLang.High EvmSemantics EVM Flow Simplify

inductive History where
  | same
  | reused
  | captured (start : List Fee) (distance : Nat) (body : History)
  | «alias»
  | closed (first : History)
  | inside (body : History)
  | pair (first tail : History)
  | branch (yes no : History)
  | meter (fees : List Fee) (body : History)
  | prepay (fees : List Fee) (taken : Bool) (tail : History)
  | selected (taken : Bool) (body : History)
  deriving Inhabited

def History.changed : History → Bool
  | .same => false
  | _ => true

/-- Reusing a getter changes no branch. Only a removed choice needs
    to reconstruct and check the projected source layout. -/
def History.pruned : History → Bool
  | .selected .. | .prepay .. | .closed .. => true
  | .pair a b | .branch a b => a.pruned || b.pruned
  | .meter _ body | .inside body | .captured _ _ body => body.pruned
  | .same | .reused | .alias => false

/-- Apply just the proven control decisions to the pre-tracking tree
    used for layout recovery. Keep the original expressions and prices
    on every retained path. A mismatch rejects this optional pass. -/
def History.project (e : EvmLang.High.Expr) : History → Option EvmLang.High.Expr
  | .same | .reused | .alias => some e
  | .captured _ _ body => body.project e
  | .closed first => do
    let .seq a _ := e | none
    first.project a
  | .inside inner => do
    let .loop ks body := e | none
    return .loop ks (← inner.project body)
  | .pair first tail => match e with
    | .seq a b => do return .seq (← first.project a) (← tail.project b)
    | .bind w ns a b => do return .bind w ns (← first.project a) (← tail.project b)
    | _ => none
  | .branch yes no => do
    let .branch c a b := e | none
    return .branch c (← yes.project a) (← no.project b)
  | .meter _ next => do
    let .meter fs body := e | none
    return .meter fs (← next.project body)
  | .prepay _ _ tail => do
    let .seq (.meter fs (.branch ..)) body := e | none
    let .bind w ns rhs rest ← tail.project body | none
    match rhs with
    | .meter gs value => return .bind w ns (.meter (fs ++ gs) value) rest
    | .apply _ [] [] =>
      -- A reused getter gained its own explicit fee. The original
      -- getter still pays it natively in the projected layout.
      let .pair .reused _ := tail | none
      guard ((EnvNative.sample? rhs).any (fun op => op.1.isSome))
      return .bind w ns (.meter fs rhs) rest
    | _ => none
  | .selected flag child => do
    let .branch _ a b := e | none
    child.project (if flag then a else b)
termination_by structural h => h

/-- Combine changes made before and after the environment pass. If a
    later decision removes an arm, discard the changes inside that arm
    as well. Keep the charge path of the original expression. -/
def History.compose? : History → History → Option History
  | .same,b => some b
  | a,.same => some a
  | .captured fs n part,b => do return .captured fs n (← part.compose? b)
  | .selected choice part,b => do return .selected choice (← part.compose? b)
  | .closed first,b => do return .closed (← first.compose? b)
  | .pair first _,.closed b => do return .closed (← first.compose? b)
  | .inside a,.inside b => do return .inside (← a.compose? b)
  | .meter fs a,.meter _ b => do return .meter fs (← a.compose? b)
  | .pair .same a,.prepay fs flag b => do return .prepay fs flag (← a.compose? b)
  | .pair (.meter prior (.branch yes no)) a,.prepay fs flag b => do
    -- Only the rejected branch may have changed. The selected unit
    -- inherits no edit, and its price positions must stay aligned.
    let .same := (if flag then yes else no) | none
    guard (prior.length == fs.length)
    return .prepay fs flag (← a.compose? b)
  | .pair a b,.pair c d => do return .pair (← a.compose? c) (← b.compose? d)
  | .branch a b,.branch c d => do return .branch (← a.compose? c) (← b.compose? d)
  | .branch a b,.selected flag part => do
    if flag then return .selected true (← a.compose? part)
    else return .selected false (← b.compose? part)
  | _,_ => none
termination_by structural a _ => a

def History.after (body : History) (frames : Nat := 1) : History :=
  if body.changed then Nat.repeat (fun h => .pair .same h) frames body else .same

def metered (fees : List Fee) (h : History) :=
  if h.changed then History.meter fees h else .same

def joined (branch : Bool) (a b : History) :=
  if a.changed || b.changed then (if branch then History.branch a b else .pair a b) else .same

private structure Input (q : Names) (source : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  out : Option Key
  history : History
  correct : Gives q source term out

structure Edit (q : Names) (source : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  history : History
  correct : Safe q source term

/-- Only consider an explicit metered choice. Other conditionals may
    implement an internal region dispatcher or the result of a call. -/
def jump (fees : List Fee) : Bool :=
  match fees.getLast? with
  | some (.fixed 10) => true
  | _ => false

private structure Earlier (q : Names) (name : String) where
  localId : Nat
  cost : Nat
  key : Key
  correct : Gives q (.apply name [] []) (.meter [.fixed cost] (.var localId)) (some key)

/-- Match the name and the binding. A similar-looking primitive, an
    intervening shadow or an unstable observation cannot be reused. -/
private def earlier? (q : Names) (name : String) : Option (Earlier q name) := do
  let ⟨(n,key),found⟩ ← (q.find? fun (_,k) => match k with
    | .field r _ => r.name == name
    | .word _ | .offset .. => false).attach
  match eq : key with
  | .word _ | .offset .. => none
  | .field r ok =>
    if same : name = r.name then
      return ⟨n,Gas.baseCost .Osaka r.op,.field r ok,by
        subst name
        apply Gives.cached
        rw [← eq]
        exact List.mem_of_find?_eq_some found⟩
    else none

private def reuse? (q : Names) : (e : EvmLang.High.Expr) → Option (Input q e)
  | .meter fs (.apply name [] []) => do
    guard (fs.length < 128)
    let val ← earlier? q name
    return ⟨.meter (fs ++ [.fixed val.cost]) (.var val.localId),some val.key,.meter fs .reused,
      Gives.prepaid val.correct⟩
  | .apply name [] [] => do
    let val ← earlier? q name
    return ⟨.meter [.fixed val.cost] (.var val.localId),some val.key,.reused,val.correct⟩
  | _ => none

private def effect? (q : Names) : (e : EvmLang.High.Expr) → Option (Input q e)
  | .apply "evm.sstore" [] [k,v] =>
    if ok : admissibleList true limit [k,v] then some ⟨_,none,.same,Gives.write q .storage ok⟩ else none
  | .apply "evm.tstore" [] [k,v] =>
    if ok : admissibleList true limit [k,v] then some ⟨_,none,.same,Gives.write q .transient ok⟩ else none
  | .apply name [] args =>
    if ok : logging name ∧ admissibleList true limit args then
      some ⟨_,none,.same,Gives.emit q ok.1 ok.2⟩
    else none
  | _ => none

private def leaf? (q : Names) (e : EvmLang.High.Expr) : Option (Input q e) := do
  if ok : admissible true limit e then
    -- An older field calculation is useful after modular addition
    -- cancels a literal offset. Reusing it adds no native fee.
    if let some v := shift? q e then
      -- Preserve explicit alignment and size expressions when the
      -- result is still displaced. Keep the key for later guards.
      if v.key matches .offset .. then return ⟨e,some v.key,.same,v.keep ok⟩
      if let some ⟨(n,prior),found⟩ := (q.find? fun (p : Nat × Key) => decide (p.2 = v.key)).attach then
        if eq : prior = v.key then
          return ⟨.var n,some v.key,.alias,by
            apply v.reuse ok
            rw [← eq]
            exact List.mem_of_find?_eq_some found⟩
      return ⟨e,some v.key,.same,v.keep ok⟩
    return ⟨e,atom q e,.same,Gives.term q ok⟩
  if let some ⟨op,ok⟩ := EnvNative.sample? e then
    return ⟨e,field op,.same,Gives.native q ok.down⟩
  effect? q e

open private Erase.site? Erase.Site.valid from Decompiler.High.Track.ExternalCopy

/-- A copy changes the byte buffer while leaving stable message
    projections untouched. Continue only from the exact successful
    write. A failed slice must still stop at the original operation. -/
private def external? (q : Names) (rhs : EvmLang.High.Expr) :
    Option (Input q (.setBuffer rhs)) := do
  let site ← Erase.site? (fun _ _ => true) rhs
  return ⟨.setBuffer rhs,none,.same,by
    intro src d s x a b r held after
    rcases Erase.Site.valid site (d := d) (x := x) (ks := a) r with
      ⟨_,path,live,bad⟩ | ⟨p,_,data,_,_,_,steps⟩
    · exact Run.stopped r.live path live bad
    let t := Erase.changeMemory s (MachineState.writeBytes s.memory data p.toNat)
    exact Run.silent (a := machine t x a (.values [.unit])) (b := machine t x b (.values [.unit]))
      r.live r.live (steps s.memory a) (steps s.memory b)
      (after (Erase.ready r _) (held.keep rfl) (fun _ h => by contradiction))⟩

private def input? (q : Names) : Nat → Bool → (e : EvmLang.High.Expr) → Option (Input q e)
  | 0,_,_ => none
  | fuel+1,_,.meter fees e => do
    if let some hit := reuse? q (.meter fees e) then return hit
    let val ← input? q fuel (jump fees) e
    return ⟨.meter fees val.term,val.out,metered fees val.history,Gives.priced val.correct⟩
  | fuel+1,_,.bind false ns a b => do
    if clear : free q ns then
      let value ← input? q fuel false a
      let rest ← input? q fuel false b
      return ⟨.bind false ns value.term rest.term,rest.out,joined false value.history rest.history,
        Gives.group clear (Gives.yields value.correct) rest.correct⟩
    else none
  | fuel+1,_,.seq a b => do
    let first ← input? q fuel false a
    let rest ← input? q fuel false b
    return ⟨.seq first.term rest.term,rest.out,joined false first.history rest.history,
      Gives.seq (Gives.yields first.correct) rest.correct⟩
  | fuel+1,paid,.branch c a b => do
    if ok : admissible true limit c then
      if let some choice := if paid then known? q c else none then
        let value ← input? q fuel false (if choice.val then a else b)
        return ⟨value.term,value.out,.selected choice.val value.history,Gives.pick ok choice value.correct⟩
      let yes ← input? q fuel false a
      let no ← input? q fuel false b
      return ⟨.branch c yes.term no.term,none,joined true yes.history no.history,
        Gives.both ok (Gives.forget yes.correct) (Gives.forget no.correct)⟩
    else none
  | _+1,_,.setBuffer e =>
    if ok : admissible true limit e then some ⟨_,none,.same,Gives.store q ok⟩ else external? q e
  | _+1,_,.apply "revert" [] [a] =>
    if ok : admissible true limit a then some ⟨_,none,.same,Gives.stop (Tail.revert (P := fun _ _ => True) ok)⟩ else none
  | _+1,_,.apply "invalid" [] [] => some ⟨_,none,.same,Gives.stop (Tail.invalid (P := fun _ _ => True))⟩
  | _+1,_,e => reuse? q e <|> leaf? q e
termination_by structural fuel => fuel

private structure Exit (q : Names) (source : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  history : History
  closed : Stops q source term

private def ends : EvmLang.High.Expr → Bool
  | .meter _ e | .bind false _ _ e => ends e
  | .apply "revert" [] [_] | .apply "invalid" [] [] => true
  | _ => false

/-- Check the original arm as well as the predicted outcome. Any private
    bindings run before the failure with their own charge points. -/
private def exit? (q : Names) : Nat → Bool → (e : EvmLang.High.Expr) → Option (Exit q e)
  | 0,_,_ => none
  | fuel+1,_,.meter fees e => do
    let part ← exit? q fuel (jump fees) e
    return ⟨.meter fees part.term,metered fees part.history,Stops.priced part.closed⟩
  | fuel+1,paid,.branch c a b => do
    guard paid
    if ok : admissible true limit c then
      let choice ← known? q c
      let part ← exit? q fuel false (if choice.val then a else b)
      return ⟨part.term,.selected choice.val part.history,Stops.pick ok choice part.closed⟩
    else none
  | fuel+1,_,.bind false [some n] e u => do
    let first ← input? q fuel false e
    let body ← exit? (push q n first.out) fuel false u
    return ⟨.bind false [some n] first.term body.term,joined false first.history body.history,
      Stops.bind first.correct body.closed⟩
  | _+1,_,.apply "revert" [] [a] =>
    if ok : admissible true limit a then
      some ⟨_,.same,Stops.closed (Tail.revert (P := fun _ _ => True) ok)⟩
    else none
  | _+1,_,.apply "invalid" [] [] => some ⟨_,.same,Stops.closed (Tail.invalid (P := fun _ _ => True))⟩
  | _,_,_ => none
termination_by structural fuel => fuel

private structure Group (q : Names) (source : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  history : History
  correct : Yields q source term

/-- Cross an expression that can produce several values. Read-only
    aliases in a branch stay in that branch. No fact about a returned
    word, status or payload is exported. -/
private def grouped? (q : Names) : Nat → (e : EvmLang.High.Expr) → Option (Group q e)
  | 0,_ => none
  | fuel+1,.meter fs e => do
    let g ← grouped? q fuel e
    return ⟨.meter fs g.term,metered fs g.history,Yields.priced g.correct⟩
  | fuel+1,.bind false ns a b => do
    if ok : free q ns then
      let first ← grouped? q fuel a
      let rest ← grouped? q fuel b
      return ⟨.bind false ns first.term rest.term,joined false first.history rest.history,
        Yields.group ok first.correct rest.correct⟩
    else none
  | fuel+1,.seq a b => do
    let first ← grouped? q fuel a
    let rest ← grouped? q fuel b
    return ⟨.seq first.term rest.term,joined false first.history rest.history,Yields.seq first.correct rest.correct⟩
  | fuel+1,.branch c a b => do
    if ok : admissible true limit c then
      let left ← grouped? q fuel a
      let right ← grouped? q fuel b
      return ⟨.branch c left.term right.term,joined true left.history right.history,
        Yields.both ok left.correct right.correct⟩
    else none
  | _+1,.tuple es =>
    if ok : admissibleList true limit es then some ⟨_,.same,Yields.tuple q ok⟩ else none
  | _+1,.apply name [] args => do
    if let some k := Transfer.recognize name then
      if ok : name = k.name ∧ Transfer.supported true args then
        return ⟨.apply name [] args,.same,by rw [ok.1]; exact Yields.message q k ok.2⟩
    let one ← input? q 1 false (.apply name [] args)
    return ⟨one.term,one.history,(Gives.yields one.correct)⟩
  | _+1,e => do
    let one ← input? q 1 false e
    return ⟨one.term,one.history,(Gives.yields one.correct)⟩
termination_by structural fuel => fuel

private structure Binding (q : Names) (ns : List (Option Nat)) (source : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  next : Names
  history : History
  correct : ∀ {a b}, Safe next a b → Safe q (.bind false ns source a) (.bind false ns term b)

private def enter? (q : Names) (ns : List (Option Nat)) (e : EvmLang.High.Expr) :
    Option (Binding q ns e) := do
  match eq : ns with
  | [some n] =>
    if let some v := input? q 32 false e then
      return ⟨v.term,push q n v.out,v.history,by rw [eq]; exact fun tail => Safe.bind v.correct tail⟩
  | _ => pure ()
  if clear : free q ns then
    if let some v := grouped? q 32 e then
      return ⟨v.term,q,v.history,fun tail => Safe.group clear v.correct tail⟩
  let pass ← Scoped.certify? e
  have empty : free [] ns = true := by
    apply List.all_eq_true.mpr
    intro x _
    cases x <;> rfl
  return ⟨e,[],.same,fun tail => Safe.fresh q (Safe.group empty (Yields.again pass.down) tail)⟩

private def original (q : Names) (e : EvmLang.High.Expr) : Edit q e :=
  ⟨e,.same,fun _ _ => Run.same _⟩

private structure Alias (i : Nat) (e : EvmLang.High.Expr) where
  term : EvmLang.High.Expr
  history : History
  valid : ReplyRead.Alias i e term

private def laterSize? (i : Nat) : (e : EvmLang.High.Expr) → Option (Alias i e)
  | .bind false [some j] (.apply "evm.returndatasize" [] []) tail =>
    some ⟨.bind false [some j] (.meter [.fixed 2] (.var i)) tail,
      .pair .reused .same,ReplyRead.Alias.bind .here⟩
  | .bind false [some j] (.meter fs (.apply "evm.returndatasize" [] [])) tail => do
    guard (fs.length < 128)
    return ⟨.bind false [some j] (.meter (fs ++ [.fixed 2]) (.var i)) tail,
      .pair (.meter fs .reused) .same,ReplyRead.Alias.bind .priced⟩
  | _ => none

private def sizeUse? (i : Nat) : (e : EvmLang.High.Expr) → Option (Alias i e)
  | .seq (.meter fs (.setBuffer rhs)) body => do
    let last ← laterSize? i body
    let copy ← ReplyRead.copy? rhs
    return ⟨.seq (.meter fs (.setBuffer rhs)) last.term,
      .pair .same last.history,ReplyRead.Alias.copy copy.down last.valid⟩
  | e => laterSize? i e

/-- Mutable reads cannot enter the environment table. Reuse the reply
    size only after checking the entire interval between two samples. -/
private def repeatSize (q : Names) (ns : List (Option Nat)) (e u : EvmLang.High.Expr) :
    Edit q (.bind false ns e u) :=
  match (generalizing := true) ns with
  | [some i] => Id.run do
    let some read := ReplyRead.first? e | return original q _
    let some next := sizeUse? i u | return original q _
    return ⟨.bind false [some i] e next.term,.pair .same next.history,ReplyRead.Alias.use read.down next.valid⟩
  | _ => original q _

private def walk : Nat → (q : Names) → Bool → (e : EvmLang.High.Expr) → Edit q e
  | 0,q,_,e => original q e
  | fuel+1,q,_,.meter fs e =>
    let t := walk fuel q (jump fs) e
    if t.history.changed then ⟨.meter fs t.term,.meter fs t.history,Safe.priced t.correct⟩
    else original q _
  | fuel+1,q,_,.bind false ns e u =>
    if let some pair := CalldataRead.plan? q ns e u then
      let rest := walk fuel pair.next false pair.tail
      let last := History.pair (.meter pair.later .reused) (.pair .same rest.history)
      let history := History.captured pair.start pair.distance (last.after pair.distance)
      ⟨pair.wrap rest.term,history,pair.valid rest.correct⟩
    else
      match enter? q ns e with
      | some v =>
        let t := walk fuel v.next false u
        if v.history.changed || t.history.changed then
          ⟨.bind false ns v.term t.term,.pair v.history t.history,v.correct t.correct⟩
        else original q _
      | none => repeatSize q ns e u
  | fuel+1,q,_,.seq e u =>
    let first := (input? q 32 false e).map fun v =>
      (⟨v.term,v.history,Gives.yields v.correct⟩ : Group q e)
    match first <|> grouped? q 32 e with
    | some v => Id.run do
      if ends v.term then
        if let some done := exit? q 32 false e then
          return ⟨done.term,.closed done.history,Stops.skip done.closed⟩
      let t := walk fuel q false u
      if v.history.changed || t.history.changed then
        return ⟨.seq v.term t.term,.pair v.history t.history,Safe.discard v.correct t.correct⟩
      return original q _
    | none => original q _
  | fuel+1,q,paid,.branch c a b =>
    if ok : admissible true limit c then
      match (if paid then known? q c else none) with
      | some choice =>
        let taken := walk fuel q false (if choice.val then a else b)
        ⟨taken.term,.selected choice.val taken.history,Safe.pick ok choice taken.correct⟩
      | none =>
        let yes := walk fuel q false a
        let no := walk fuel q false b
        if yes.history.changed || no.history.changed then
          ⟨.branch c yes.term no.term,.branch yes.history no.history,Safe.both ok yes.correct no.correct⟩
        else original q _
    else original q _
  | _+1,q,_,e => original q e
termination_by structural fuel => fuel

def optimize? (e : EvmLang.High.Expr) : Option (Edit [] e) :=
  let t := walk 1024 [] false e
  if t.history.changed then some t else none

def publish (e : Evidence) (edit : Edit [] e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := edit.term},Run.fromStart e.proof
    (fun _ ready _ => edit.correct ready (by simp [Holds]))⟩

end Decompiler.High.Track.Decisions
