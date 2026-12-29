import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.Forwarded
import Decompiler.High.Outline.WordRead

/-!
Two consecutive independent reads can return a pair of words.
Only the first price list is on the call. The second address
parameter supplies both the original memory charge and the
zero-padded read. A failed price can still stop either read.
-/
namespace Decompiler.High.Outline.ReadPair
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify
open private Forwarded.argument from Decompiler.High.Outline.Forwarded
open private returned bindResult from Decompiler.High.Outline.Return
open private paid from Decompiler.High.Outline.Payments

def fees (addr : Operand) : List Fee := [.fixed 3,.memory 3 addr (.const 32) 0]

private def load (p : UInt256) := WordRead.decode .buffer (.literal (.uint p))

private def readAt (i : Nat) := WordRead.decode (.var 0) (.var i)

private def lastLine (k : Nat) (r : UInt256) (u : Expr) : Expr :=
  .bind false [some k] (.meter (fees (.const r.toNat)) (load r)) u

private def lastRead : Expr :=
  .bind false [some 4] (.meter (fees (.var 2)) (readAt 2)) (yieldValues [3,4])

def declaration (id : Nat) : Func :=
  ⟨id,[(0,.bytes),(1,.number),(2,.number)],[.number,.number],
    .bind false [some 3] (readAt 1) lastRead⟩

def source (n k : Nat) (fs : List Fee) (p r : UInt256) (u : Expr) : Expr :=
  .bind false [some n] (Meters fs (load p)) (lastLine k r u)

private def arguments (p r : UInt256) : List Expr := [.literal (.uint p),.literal (.uint r)]

def replacement (n k id : Nat) (fs : List Fee) (p r : UInt256) (v : Expr) : Expr :=
  .bind false [some n,some k] (.invoke id (Meters fs .buffer::arguments p r)) v

private def gather (id : Nat) (p r : UInt256) (ks : List Kont) :=
  Kont.collect (.fn id) [] (arguments p r)::ks

private def frame (m : ByteArray) (p r : UInt256) : Locals :=
  [(0,contents m),(1,.uint p),(2,.uint r)]

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals} {a b : List Kont}
  {n k id : Nat} {fs : List Fee} {p r : UInt256} {u v : Expr} {R : Machine → Machine → Prop}

private theorem enter (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (replacement n k id fs p r v) pre) []
      (machine s y (gather id p r (.bind [some n,some k] v::b)) (.eval (Meters fs .buffer))) := by
  let ks := Kont.bind [some n,some k] v::b
  let args := Meters fs .buffer::arguments p r
  have prepare : d.step (machine s y ks (.eval (.invoke id args))) =
      some (machine s y ks (.args (.fn id) [] args),[]) := by rw [step_live live]; rfl
  have take : d.step (machine s y ks (.args (.fn id) [] args)) =
      some (machine s y (gather id p r ks) (.eval (Meters fs .buffer)),[]) := by rw [step_live live]; rfl
  cases pre with
  | true => exact scopes prepare ⟨0,Steps.one take⟩
  | false =>
    have start : d.step (machine s y b (.eval (replacement n k id fs p r v))) =
        some (machine s y ks (.eval (.invoke id args)),[]) := by rw [step_live live]; rfl
    exact scopes start (scopes prepare ⟨0,Steps.one take⟩)

private theorem invoke (live : s.isDone = false)
    (found : d.functions.find? (·.name == id) = some (declaration id)) :
    Silent d (machine s y (gather id p r b) (.eval .buffer))
      (machine s (frame s.memory p r) (.bind [some 3] lastRead::.restore y::b) (.eval (readAt 1))) := by
  let image := contents s.memory
  let t := Target.fn id
  let env := frame s.memory p r
  have one : d.step (machine s y (gather id p r b) (.eval .buffer)) =
      some (machine s y (gather id p r b) (.values [image]),[]) := by rw [step_live live]; rfl
  have two : d.step (machine s y (gather id p r b) (.values [image])) =
      some (machine s y b (.args t [image] (arguments p r)),[]) := by rw [step_live live]; rfl
  have run : d.step (machine s y b (.args t [.uint r,.uint p,image] [])) =
      some (machine s env (.restore y::b) (.eval (declaration id).body),[]) := by
    rw [step_live live]
    change (do
      let func ← d.functions.find? (fun (f : Func) => f.name == id)
      guard (func.params.length == [image,.uint p,.uint r].length)
      let args := (func.params.map Prod.fst).zip [image,.uint p,.uint r]
      some (machine s args (.restore y::b) (.eval func.body),[])) = _
    rw [found]; rfl
  have start : d.step (machine s env (.restore y::b) (.eval (declaration id).body)) =
      some (machine s env (.bind [some 3] lastRead::.restore y::b) (.eval (readAt 1)),[]) := by
    rw [step_live live]; rfl
  apply (Silent.one one).then
  apply (Silent.one two).then
  apply (Forwarded.argument (e := .literal (.uint p)) (w := .uint p) live t [image]
    [.literal (.uint r)] (fun _ => .one (by rw [step_live live]; rfl))).then
  apply (Forwarded.argument (e := .literal (.uint r)) (w := .uint r) live t [.uint p,image]
    [] (fun _ => .one (by rw [step_live live]; rfl))).then
  exact (Silent.one run).then (.one start)

private theorem read {i : Nat} (live : s.isDone = false) (bound : i < 3)
    (buffer : y.lookup 0 = some (contents s.memory)) (address : y.lookup i = some (.uint p))
    (done : ∀ w, Pair d d' R (machine s x a (.values [w])) (machine s y b (.values [w]))) :
    Pair d d' R (machine s x a (.eval (load p))) (machine s y b (.eval (readAt i))) := by
  have l := evaluateWith (limit := 0) (d := d) true x a live (load p) (by rfl)
  have r := evaluate (limit := 3) (d := d') y b live (readAt i)
    (by simp [readAt,WordRead.decode,simple,admissible,admissibleList,bound]; exact ⟨rfl,rfl⟩)
  have same : readTerm (image s true) x (load p) = compute y (readAt i) := by
    simp only [load,readAt,WordRead.decode,compute,readTerm,readTerms,buffer,address]
    rfl
  rw [same] at l
  cases outcome : compute y (readAt i) with
  | none =>
    rw [outcome] at l
    obtain ⟨_,steps,running,bad⟩ := l
    exact ⟨_,_,steps,⟨0,.nil _⟩,running,live,.stuck bad⟩
  | some w =>
    rw [outcome] at l r
    exact before l r (done w)

private theorem debit {f g : Fee} {gs : List Fee} {t : State} (live : s.isDone = false)
    (l : charge x s f = some t) (r : charge y s g = some t)
    (done : t.isDone = false → Pair d d' R (machine t x a (.eval (.meter fs u)))
      (machine t y b (.eval (.meter gs v)))) :
    Pair d d' R (machine s x a (.eval (.meter (f::fs) u)))
      (machine s y b (.eval (.meter (g::gs) v))) := by
  have lo := paid (d := d) (a := a) (fees := fs) (src := u) live l
  have hi := paid (d := d') (a := b) (fees := gs) (src := v) live r
  cases running : t.isDone with
  | true => exact ⟨_,_,⟨0,.nil _⟩,⟨0,.nil _⟩,live,live,.exit lo hi running running⟩
  | false =>
    rw [show observeExit t = [] by simp [observeExit,running]] at lo hi
    exact before (.one lo) (.one hi) (done running)

private theorem paySecond (live : s.isDone = false) (address : y.lookup 2 = some (.uint r))
    (done : ∀ t : State, t.isDone = false → t.memory = s.memory →
      Pair d d' R (machine t x a (.eval u)) (machine t y b (.eval v))) :
    Pair d d' R (machine s x a (.eval (.meter (fees (.const r.toNat)) u)))
      (machine s y b (.eval (.meter (fees (.var 2)) v))) := by
  let t := pay s 3 s.activeWords.toNat
  apply debit (t := t) live rfl rfl
  intro ok
  have fits : MachineState.activeWordsAfter t.activeWords.toNat r.toNat 32 < UInt256.size :=
    Bytes.bound _ r 32 t.activeWords.val.isLt
  have quote {env : Locals} {o : Operand} (hit : o.resolve env = some r.toNat) :
      (Fee.memory 3 o (.const 32) 0).quote env t.activeWords.toNat =
        some (3 + MachineState.memExpansionDelta t.activeWords.toNat r.toNat 32,
          MachineState.activeWordsAfter t.activeWords.toNat r.toNat 32) := by
    simp [Fee.quote,hit,show Operand.resolve env (.const 32) = some 32 from rfl,guard,fits]
  have found : Operand.resolve y (.var 2) = some r.toNat := by rw [Operand.resolve,address]; rfl
  apply debit ok (charge_of_quote (quote rfl)) (charge_of_quote (quote found))
  intro active
  have preserved (h : State) (c w : Nat) : (pay h c w).memory = h.memory := by unfold pay; split <;> rfl
  apply before _ _ (done _ active ((preserved _ _ _).trans (preserved _ _ _))) <;>
    apply Silent.one <;> rw [step_live active] <;> rfl

private def next (q : Scope) (n k : Nat) := ScopeAfter q [k,n] [n,k]

private theorem deliver (live : s.isDone = false) (active : q.table ≠ [])
    (clean : q.subst.isEmpty = true) (distinct : n ≠ k) (first second : Scalar) :
    Pair d d' (Resume q (next q n k) x y a b u v)
      (machine s ((n,first)::x) (.bind [some k] u::.pop 1::a) (.values [second]))
      (machine s ((3,first)::z) (.bind [some 4] (yieldValues [3,4])::.pop 1::.restore y::
        .bind [some n,some k] v::b) (.values [second])) := by
  let env : Locals := (4,second)::(3,first)::z
  let ks := Kont.bind [some n,some k] v::b
  let values := [first,second]
  have selected : select env [3,4] = some values := by rfl
  have tuple := returned (d := d') (a := .pop 1::.pop 1::.restore y::ks) live selected
  have result := returnFrom (x := env) (y := y) (d := d') (a := ks) live values 2
  have ext : Extension q (next q n k) [(k,second),(n,first)] [(n,first),(k,second)] := by
    apply restored (xs := [(k,second),(n,first)]) (ys := [(n,first),(k,second)])
      (bound := [k,n]) (live := [n,k]) (Scope.tracks_table active) clean rfl
    · simp [or_comm]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact ⟨first,by simp [List.lookup,beq_eq_false_iff_ne.mpr distinct],by simp⟩
      · exact ⟨second,by simp,by simp [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm distinct)]⟩
    · simp
  refine ⟨machine s ((k,second)::(n,first)::x) (.pop 1::.pop 1::a) (.eval u),
    machine s ((n,first)::(k,second)::y) (.pop 2::b) (.eval v),
    .one (letStep live second),?_,live,live,.success (.nextExpr (.frame ext))⟩
  have bind := bindResult (d := d') (y := y) (b := b) (v := v) (ids := [n,k]) (vs := values)
    live rfl (by simp)
  exact (Silent.one (letStep live second)).then (tuple.then (result.then (.one bind)))

private theorem last (live : s.isDone = false) (active : q.table ≠ [])
    (clean : q.subst.isEmpty = true) (distinct : n ≠ k) (first : Scalar) :
    Pair d d' (Resume q (next q n k) x y a b u v)
      (machine s ((n,first)::x) (.pop 1::a) (.eval (lastLine k r u)))
      (machine s ((3,first)::frame s.memory p r)
        (.pop 1::.restore y::.bind [some n,some k] v::b) (.eval lastRead)) := by
  let old := (n,first)::x
  let env := (3,first)::frame s.memory p r
  let left := Kont.bind [some k] u::.pop 1::a
  let right := Kont.bind [some 4] (yieldValues [3,4])::.pop 1::.restore y::.bind [some n,some k] v::b
  have l : d.step (machine s old (.pop 1::a) (.eval (lastLine k r u))) =
      some (machine s old left (.eval (.meter (fees (.const r.toNat)) (load r))),[]) := by
    rw [step_live live]; rfl
  have h : d'.step (machine s env (.pop 1::.restore y::.bind [some n,some k] v::b) (.eval lastRead)) =
      some (machine s env right (.eval (.meter (fees (.var 2)) (readAt 2))),[]) := by
    rw [step_live live]; rfl
  apply before (.one l) (.one h)
  apply paySecond live rfl
  intro t ready mem
  apply read ready (by decide) (by rw [mem]; rfl) rfl
  intro second
  exact deliver ready active clean distinct first second

/-- Both reads see the very same source buffer. The second price depends
    on its own address and observes the active words left by the first.
    Competing exits and partial primitives are handled at each step. -/
theorem share (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (bill : fs.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (declaration id)) (distinct : n ≠ k)
    (p r : UInt256) (u v : Expr) :
    Fragment q (ScopeAfter q [k,n] [n,k]) (source n k fs p r u) (replacement n k id fs p r v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    let ka := Kont.bind [some n] (lastLine k r u)::a
    let kb := Kont.bind [some n,some k] v::b
    let left := machine s x ka (.eval (Meters fs (load p)))
    let right := machine s y (gather id p r kb) (.eval (Meters fs .buffer))
    have start : d.step (machine s x a (.eval (source n k fs p r u))) = some (left,[]) := by
      rw [step_live live]; rfl
    have path : Segment (language d') (Prepared s y b (replacement n k id fs p r v) pre) [] right :=
      enter live pre
    have paired : Pair d d' (Resume q (next q n k) x y a b u v) left right := by
      apply firstPrices live agree bill
      intro t ready
      have call := invoke (d := d') (id := id) (p := p) (r := r) (y := y) (b := kb) ready
        (by rw [← table]; exact found)
      apply before ⟨0,.nil _⟩ call
      apply read ready (by decide) rfl rfl
      intro w
      exact before (.one (letStep ready w)) (.one (letStep ready w)) (last ready active clean distinct w)
    obtain ⟨l,r,⟨_,steps⟩,⟨n,finish⟩,result⟩ := paired
    obtain ⟨m,startPath⟩ := path
    exact ⟨l,r,⟨_,Steps.cons start steps⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using startPath.append finish⟩,result⟩

end Decompiler.High.Outline.ReadPair
