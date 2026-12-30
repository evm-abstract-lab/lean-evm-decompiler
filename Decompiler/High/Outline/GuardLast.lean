import Decompiler.High.Outline.GuardRead
import Decompiler.High.Outline.ReplyChoice

/-!
When an unsigned predecessor must be in range, return the nonempty
flag and the predecessor together. The caller tests the flag before
using the index. Its three price lists precede the same three possible
outcomes, including a failing read or a failing subtraction.
-/
namespace Decompiler.High.Outline.GuardLast
open EvmLang EvmLang.High EvmSemantics EVM Flow Simplify
open Track.Choice.ReadTest (paid prices)
open private GuardRead.bound GuardRead.discardSlot GuardRead.tupleShape
  from Decompiler.High.Outline.GuardRead
local notation "Expr" => EvmLang.High.Expr

def previous (n : Nat) : Expr := .apply "-" [] [.var n,.literal (.uint 1)]
def nonempty (n : Nat) : Expr := .apply "!=" [] [.var n,.literal (.uint 0)]
def test (n k : Nat) : Expr := .apply "<" [] [.var k,.var n]

/-- This comparison is unsigned even if an operand is held as a
    signed scalar. In particular the predecessor of zero wraps. -/
private theorem previous_lt (w : UInt256) :
    decide ((UInt256.sub w 1).toNat < w.toNat) = (w != 0) := by
  by_cases zero : w = 0
  · subst w; rfl
  have pos : 0 < w.toNat := Nat.pos_of_ne_zero (by
    intro h
    apply zero
    cases w
    congr
    exact Fin.ext h)
  have top : w.toNat < UInt256.size := w.val.isLt
  change decide ((UInt256.size-1+w.toNat) % UInt256.size < w.toNat) = _
  rw [show UInt256.size-1+w.toNat = w.toNat-1+UInt256.size by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (show w.toNat-1 < UInt256.size by omega)]
  simp [zero,show w.toNat-1 < w.toNat by omega]

private theorem combine {v i : Scalar} (ok : oneValue "-" [] [v,.uint 1] = some i) :
    ∃ b, oneValue "<" [] [i,v] = some (.boolean b) ∧
      oneValue "!=" [] [v,.uint 0] = some (.boolean b) := by
  cases v <;> try contradiction
  all_goals
    rename_i w
    change some (Scalar.uint (UInt256.sub w 1)) = some i at ok
    cases ok
    refine ⟨w != 0,?_,rfl⟩
    change some (Scalar.boolean (decide ((UInt256.sub w 1).toNat < w.toNat))) = _
    rw [previous_lt]

structure Site where
  slot : Nat
  index : Nat
  load : List Fee
  value : Expr
  subtract : List Fee
  gate : List Fee

namespace Site
variable (p : Site)

def decision (yes no u : Expr) : Expr :=
  .seq (.meter p.gate (.branch (test p.slot p.index) yes no)) u

def middle (yes no u : Expr) : Expr :=
  .bind false [some p.index] (.meter p.subtract (previous p.slot)) (p.decision yes no u)

def source (yes no u : Expr) : Expr :=
  .bind false [some p.slot] (.meter p.load p.value) (p.middle yes no u)

def next (q : Scope) := ScopeAfter q [p.index,p.slot] [p.index]

def hidden : GuardRead.Site := ⟨p.slot,p.load,p.value,p.subtract,previous p.slot⟩

def after (yes no l r v : Expr) : Expr :=
  .seq ((GuardRead.check yes no l r).term (.var p.slot)) v

def wait (yes no l r v : Expr) (ks : List Kont) :=
  Kont.bind [some p.slot,some p.index] (p.after yes no l r v)::ks

def head : Expr := .meter p.load (.meter p.subtract (.meter p.gate .buffer))

def call (id : Nat) (ns : List Nat) : Expr := .invoke id (p.head::ns.map EvmLang.High.Expr.var)

def use (id : Nat) (ns : List Nat) (yes no l r v : Expr) : Expr :=
  .bind false [some p.slot,some p.index] (p.call id ns) (p.after yes no l r v)

end Site

def outputs (n : Nat) : Expr := .tuple [nonempty n,previous n]

def declaration (id : Nat) (ns : List Nat) (value : Expr) : Func :=
  ⟨id,(Parameters.buffered ns).signature,[.boolean,.number],
    .bind false [some (initial ns).next] value (outputs (initial ns).next)⟩

variable {p : Site} {ns : List Nat} {q : Scope} {x y z : Locals}
  {d d' : Document} {s : State} {a b : List Kont} {id : Nat}
  {yes no yes' no' u v : Expr} {w i : Scalar} {flag : Bool}

private theorem agree (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (diff : p.slot ≠ p.index) (w i : Scalar) (flag : Bool) :
    Extension q (p.next q) [(p.index,i),(p.slot,w)] [(p.slot,.boolean flag),(p.index,i)] := by
  refine restored (bound := [p.index,p.slot]) (live := [p.index]) (Scope.tracks_table active) clean rfl ?_ ?_ (by simp)
  · simp [or_comm]
  · intro n here
    obtain rfl := List.mem_singleton.mp here
    exact ⟨i,by simp [List.lookup],by simp [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm diff)]⟩

private def allowed (q : Scope) (p : Site) (x y : Locals) (a b : List Kont)
    (yes no u yes' no' v : Expr) :=
  Resume q (p.next q) x y a b (.tuple [yes,no,u]) (.tuple [yes',no',v])

private theorem receive (live : s.isDone = false) (p : Site) (yes no l r v : Expr) (flag : Bool) (i : Scalar) :
    Silent d (machine s y (p.wait yes no l r v b) (.values [.boolean flag,i]))
      (machine s ((p.slot,.boolean flag)::(p.index,i)::y)
        ((GuardRead.check yes no l r).frame::.next v::.pop 2::b) (.values [.boolean flag])) := by
  let out := (p.slot,Scalar.boolean flag)::(p.index,i)::y
  let ks := Kont.next v::.pop 2::b
  refine (Silent.one (b := machine s out (.pop 2::b) (.eval (p.after yes no l r v))) ?_).then
    ((Silent.one (b := machine s out ks (.eval ((GuardRead.check yes no l r).term (.var p.slot)))) ?_).then
      ((Silent.one (b := machine s out ((GuardRead.check yes no l r).frame::ks) (.eval (.var p.slot))) ?_).then (.one ?_)))
  all_goals rw [step_live live]
  · rfl
  · rfl
  · exact (GuardRead.check yes no l r).start ..
  · change (do let z ← out.lookup p.slot
               some (machine s out ((GuardRead.check yes no l r).frame::ks) (.values [z]),[])) = _
    simp [out,ks,List.lookup]

private theorem reply (live : s.isDone = false) (value : Value (initial ns) p.value)
    (same : Matches (initial ns) x z s.memory)
    (hit : readTerm (some (contents s.memory)) x p.value = some w)
    (subtracted : oneValue "-" [] [w,.uint 1] = some i)
    (ok : oneValue "!=" [] [w,.uint 0] = some (.boolean flag)) :
    Silent d (machine s z (.restore y::b) (.eval (declaration id ns value.term).body))
      (machine s y b (.values [.boolean flag,i])) := by
  let slot := (initial ns).next
  let ks := Kont.bind [some slot] (outputs slot)::.restore y::b
  have go : d.step (machine s z (.restore y::b) (.eval (declaration id ns value.term).body)) =
      some (machine s z ks (.eval value.term),[]) := by rw [step_live live]; rfl
  have run := evaluate (d := d) z ks live _ value.pure
  rw [← value.equal same.lookup same.buffer,hit] at run
  have terms : simpleList (slot+1) [nonempty slot,previous slot] = true := by
    simp [simpleList,admissibleList,nonempty,previous,admissible,
      show unaryOutput "-" [] = true from rfl,show unaryOutput "!=" [] = true from rfl]
  have get : computeList ((slot,w)::z) [nonempty slot,previous slot] = some [.boolean flag,i] := by
    have valid : readTerm none ((slot,w)::z) (nonempty slot) = some (.boolean flag) := by
      simp only [nonempty,readTerm,readTerms,List.lookup,beq_self_eq_true]
      exact ok
    have prior : readTerm none ((slot,w)::z) (previous slot) = some i := by
      simp only [previous,readTerm,readTerms,List.lookup,beq_self_eq_true]
      exact subtracted
    simp [computeList,readTerms,valid,prior]
  exact (Silent.one go).then (Silent.then run ((Silent.one (letStep live w)).then
    ((ReplyBuffer.tupleValues live terms get).then (returnFrom live _ 1))))

private theorem original (live : s.isDone = false) (diff : p.slot ≠ p.index)
    (same : oneValue "<" [] [i,w] = some (.boolean flag)) :
    Silent d (machine s ((p.index,i)::(p.slot,w)::x) a (.eval (.branch (test p.slot p.index) yes no)))
      (machine s ((p.index,i)::(p.slot,w)::x) (.choose yes no::a) (.values [.boolean flag])) := by
  let env := (p.index,i)::(p.slot,w)::x
  let c := test p.slot p.index
  have go : d.step (machine s env a (.eval (.branch c yes no))) =
      some (machine s env (.choose yes no::a) (.eval c),[]) := by rw [step_live live]; rfl
  have valid : simple (p.slot+p.index+1) c = true := by
    simp [simple,c,test,admissible,admissibleList,show unaryOutput "<" [] = true from rfl] <;> omega
  have read : compute env c = some (.boolean flag) := by
    simp only [compute,env,c,test,readTerms,readTerm,List.lookup,beq_self_eq_true,
      beq_eq_false_iff_ne.mpr diff]
    exact same
  have run := evaluate (d := d) env (.choose yes no::a) live _ valid
  rw [read] at run
  exact (Silent.one go).then run

private theorem runBinding {n limit : Nat} {e tail : Expr} {m : Machine}
    {R : Machine → Machine → Prop} (live : s.isDone = false) (other : m.done = false)
    (ok : admissible true limit e = true)
    (next : ∀ out, readTerm (some (contents s.memory)) x e = some out →
      Pair d d' R (machine s ((n,out)::x) (.pop 1::a) (.eval tail)) m) :
    Pair d d' R (machine s x (.bind [some n] tail::a) (.eval e)) m := by
  have run := evaluateWith (d := d) true x (.bind [some n] tail::a) live e ok
  cases hit : readTerm (image s true) x e with
  | none =>
    rw [hit] at run
    obtain ⟨_,path,awake,bad⟩ := run
    exact before path ⟨0,.nil _⟩ (stuck awake other bad)
  | some out =>
    rw [hit] at run
    exact before (Silent.then run (.one (letStep live out))) ⟨0,.nil _⟩ (next out hit)

structure Ready (q : Scope) (p : Site) (ns : List Nat) (id : Nat)
    (value : Value (initial ns) p.value) : Prop where
  active : q.table ≠ []
  clean : q.subst.isEmpty = true
  diff : p.slot ≠ p.index
  known : ∀ j ∈ ns, q.visible j = true
  first : p.load.all (paid q none) = true
  second : p.subtract.all (paid q (some p.slot)) = true
  third : p.gate.all (paid (p.hidden.next q) (some p.index)) = true
  found : q.table.find? (·.name == id) = some (declaration id ns value.term)

namespace Ready
variable {value : Value (initial ns) p.value} (r : Ready q p ns id value)
include r

private theorem afterIndex (live : s.isDone = false) (ok : q.agree x y) (table : q.table = d'.functions)
    (hit : readTerm (some (contents s.memory)) x p.value = some w)
    (subtracted : oneValue "-" [] [w,.uint 1] = some i) :
    Pair d d' (allowed q p x y a b yes no u yes' no' v)
      (machine s ((p.index,i)::(p.slot,w)::x) (.pop 1::.pop 1::a) (.eval (p.decision yes no u)))
      (machine s y (gather id ns (p.wait yes no yes' no' v b)) (.eval (.meter p.gate .buffer))) := by
  have earlier := GuardRead.discardSlot r.active r.clean p.hidden w
  apply before (.one ((step_live live).trans rfl)) ⟨0,.nil _⟩
  apply (prices (GuardRead.bound (earlier.agrees x y ok) p.index i) r.third).run live
  intro t ready mem
  obtain ⟨args,old,new⟩ := capture r.active r.clean ok r.known
  have params : (declaration id ns value.term).params.map Prod.fst = 0 :: List.range' 1 ns.length := by
    simp [declaration,Parameters.signature,Parameters.others,List.map_map,Function.comp_def]
  have enter := Outline.invoke (d := d') (b := p.wait yes no yes' no' v b) ready new params (by rw [← table]; exact r.found)
  obtain ⟨bit,less,flag⟩ := combine subtracted
  have deliver := reply (d := d') (id := id) (b := p.wait yes no yes' no' v b) (y := y)
    ready value (initial_matches _ old) (w := w) (by rw [mem]; exact hit) subtracted flag
  exact ⟨_,_,original ready r.diff less,enter.then (deliver.then (receive ready p yes no yes' no' v bit i)),
    ready,ready,.success (.statement (agree r.active r.clean r.diff w i bit) rfl rfl
      (GuardRead.check yes no yes' no').valid)⟩

private theorem afterLoad (live : s.isDone = false) (ok : q.agree x y) (table : q.table = d'.functions)
    (hit : readTerm (some (contents s.memory)) x p.value = some w) :
    Pair d d' (allowed q p x y a b yes no u yes' no' v)
      (machine s ((p.slot,w)::x) (.pop 1::a) (.eval (p.middle yes no u)))
      (machine s y (gather id ns (p.wait yes no yes' no' v b)) (.eval (.meter p.subtract (.meter p.gate .buffer)))) := by
  apply before (.one ((step_live live).trans rfl)) ⟨0,.nil _⟩
  apply (prices (GuardRead.bound ok p.slot w) r.second).run live
  intro t ready mem
  have valid : admissible true (p.slot+1) (previous p.slot) = true := by
    simp [previous,admissible,admissibleList,show unaryOutput "-" [] = true from rfl]
  refine runBinding ready ?_ valid ?_
  · exact ready
  intro result subtracted
  simp only [previous,readTerm,readTerms,List.lookup,beq_self_eq_true] at subtracted
  exact r.afterIndex ready ok table (w := w) (by rw [mem]; exact hit) subtracted

theorem share (yes no u yes' no' v : Expr) :
    Fragment q (p.next q) (p.source yes no u) (p.use id ns yes no yes' no' v)
      (.tuple [yes,no,u]) (.tuple [yes',no',v]) where
  statement := rfl
  runs := by
    intro d d' table s live x y ok a b pre _
    let ks := p.wait yes no yes' no' v b
    let args := Control.args (.fn id) [] (p.head::ns.map EvmLang.High.Expr.var)
    have call : d'.step (machine s y ks (.eval (p.call id ns))) =
        some (machine s y ks args,[]) := by rw [step_live live]; rfl
    have first : d'.step (machine s y ks args) =
        some (machine s y (gather id ns ks) (.eval p.head),[]) := by rw [step_live live]; rfl
    have go : Pair d d' (allowed q p x y a b yes no u yes' no' v)
        (machine s x (.bind [some p.slot] (p.middle yes no u)::a) (.eval (.meter p.load p.value)))
        (machine s y ks args) := by
      apply before ⟨0,.nil _⟩ (.one first)
      apply (prices (q := q) (name := none) ok r.first).run live
      intro t ready _
      refine runBinding ready ?_ value.source ?_
      · exact ready
      intro w hit
      exact r.afterLoad ready ok table hit
    cases pre with
    | true => exact beginBoth ((step_live live).trans rfl) call go
    | false =>
      apply beginBoth ((step_live live).trans rfl) ((step_live live).trans rfl)
      exact before ⟨0,.nil _⟩ (.one call) go

end Ready

private def assemble (p : Site) (id : Nat) (ns : List Nat) (yes no : Expr) : Expr → Expr
  | .tuple [l,r,v] => p.use id ns yes no l r v
  | e => e

def replace? (q : Scope) (id : Nat) (ns : List Nat) :
    (e : Expr) → Option (Simplify.Step q e)
  | .bind false [some n] (.meter fs rhs) (.bind false [some j] (.meter gs derived)
      (.seq (.meter hs (.branch cond yes no)) u)) => do
    let p : Site := ⟨n,j,fs,rhs,gs,hs⟩
    let val ← liftValue (initial ns) rhs
    if ok : derived = previous n ∧ cond = test n j ∧ q.table ≠ [] ∧ q.subst.isEmpty = true ∧
        n ≠ j ∧ (∀ k ∈ ns, q.visible k = true) ∧ fs.all (paid q none) = true ∧
        gs.all (paid q (some n)) = true ∧ hs.all (paid (p.hidden.next q) (some j)) = true ∧
        q.table.find? (·.name == id) = some (declaration id ns val.term) then
      return ⟨.tuple [yes,no,u],p.next q,3,assemble p id ns yes no,by
        intro out code
        obtain ⟨derivedEq,condEq,active,clean,diff,known,first,second,third,found⟩ := ok
        have ready : Ready q p ns id val := ⟨active,clean,diff,known,first,second,third,found⟩
        obtain ⟨a,b,v,rfl⟩ := GuardRead.tupleShape code
        rw [derivedEq,condEq]
        exact .extract (ready.share yes no u a b v) code⟩
    else none
  | _ => none

end Decompiler.High.Outline.GuardLast
