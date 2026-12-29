import Decompiler.High.Outline.Invoke

/-!
A word read may differ from another one only in the literal address.
Its initial meter runs at the caller, before collecting either argument.
Use the same declaration as a read from a captured variable address.
-/
namespace Decompiler.High.Outline.WordRead
open EvmLang EvmLang.High EvmSemantics EVM Flow DecompilerBase.Structured Simplify

def decode (bytes addr : Expr) : Expr :=
  .apply "unpack_bytes" [.uint 256] [.apply "slice_zero_padded" [] [bytes,addr,.literal (.uint 32)]]

def offset? : (e : Expr) → Option {addr : UInt256 // decode .buffer (.literal (.uint addr)) = e}
  | .apply "unpack_bytes" [.uint 256] [.apply "slice_zero_padded" []
      [.buffer,.literal (.uint addr),.literal (.uint width)]] =>
    if h : width = 32 then some ⟨addr,by rw [h]; rfl⟩ else none
  | _ => none

def declaration (id : Nat) : Func :=
  ⟨id,[(0,.bytes),(1,.number)],[.number],
    .bind false [some 2] (decode (.var 0) (.var 1)) (.var 2)⟩

def source (n : Nat) (fs : List Fee) (addr : UInt256) (u : Expr) : Expr :=
  .bind false [some n] (Meters fs (decode .buffer (.literal (.uint addr)))) u

def replacement (n id : Nat) (fs : List Fee) (addr : UInt256) (v : Expr) : Expr :=
  .bind false [some n] (.invoke id [Meters fs .buffer,.literal (.uint addr)]) v

private def gather (id : Nat) (addr : UInt256) (ks : List Kont) :=
  Kont.collect (.fn id) [] [.literal (.uint addr)]::ks

private def frame (m : ByteArray) (addr : UInt256) : Locals :=
  [(0,contents m),(1,.uint addr)]

private def resumeAt (y : Locals) (ks : List Kont) :=
  Kont.bind [some 2] (.var 2)::.restore y::ks

variable {d d' : Document} {s : State} {q : Scope} {x y z : Locals} {a b : List Kont}
  {n id : Nat} {fs : List Fee} {addr : UInt256} {u v : Expr}

private theorem enter (live : s.isDone = false) (pre : Bool) :
    Segment (language d) (Prepared s y b (replacement n id fs addr v) pre) []
      (machine s y (gather id addr (.bind [some n] v::b)) (.eval (Meters fs .buffer))) := by
  let ks := Kont.bind [some n] v::b
  let args := [Meters fs .buffer,Expr.literal (.uint addr)]
  have prepare : d.step (machine s y ks (.eval (.invoke id args))) =
      some (machine s y ks (.args (.fn id) [] args),[]) := by rw [step_live live]; rfl
  have take : d.step (machine s y ks (.args (.fn id) [] args)) =
      some (machine s y (gather id addr ks) (.eval (Meters fs .buffer)),[]) := by rw [step_live live]; rfl
  cases pre with
  | true => exact scopes prepare ⟨0,Steps.one take⟩
  | false =>
    have bind : d.step (machine s y b (.eval (replacement n id fs addr v))) =
        some (machine s y ks (.eval (.invoke id args)),[]) := by rw [step_live live]; rfl
    exact scopes bind (scopes prepare ⟨0,Steps.one take⟩)

private theorem invoke (live : s.isDone = false)
    (found : d.functions.find? (·.name == id) = some (declaration id)) :
    Silent d (machine s y (gather id addr b) (.eval .buffer))
      (machine s (frame s.memory addr) (resumeAt y b) (.eval (decode (.var 0) (.var 1)))) := by
  let image := contents s.memory
  let pos := Scalar.uint addr
  let t := Target.fn id
  let next := Kont.collect t [image] []::b
  let env := frame s.memory addr
  have a : d.step (machine s y (gather id addr b) (.eval .buffer)) =
      some (machine s y (gather id addr b) (.values [image]),[]) := by rw [step_live live]; rfl
  have c : d.step (machine s y (gather id addr b) (.values [image])) =
      some (machine s y b (.args t [image] [.literal pos]),[]) := by rw [step_live live]; rfl
  have e : d.step (machine s y b (.args t [image] [.literal pos])) =
      some (machine s y next (.eval (.literal pos)),[]) := by rw [step_live live]; rfl
  have f : d.step (machine s y next (.eval (.literal pos))) =
      some (machine s y next (.values [pos]),[]) := by rw [step_live live]; rfl
  have g : d.step (machine s y next (.values [pos])) =
      some (machine s y b (.args t [pos,image] []),[]) := by rw [step_live live]; rfl
  have h : d.step (machine s y b (.args t [pos,image] [])) =
      some (machine s env (.restore y::b) (.eval (declaration id).body),[]) := by
    rw [step_live live]
    change (do
      let func ← d.functions.find? (fun (f : Func) => f.name == id)
      guard (func.params.length == [image,pos].length)
      let args := (func.params.map Prod.fst).zip [image,pos]
      some (machine s args (.restore y::b) (.eval func.body),[])) = _
    rw [found]; rfl
  have i : d.step (machine s env (.restore y::b) (.eval (declaration id).body)) =
      some (machine s env (resumeAt y b) (.eval (decode (.var 0) (.var 1))),[]) := by
    rw [step_live live]; rfl
  exact (Silent.one a).then ((Silent.one c).then ((Silent.one e).then ((Silent.one f).then
    ((Silent.one g).then ((Silent.one h).then (.one i))))))

private theorem deliver (live : s.isDone = false) (active : q.table ≠ [])
    (clean : q.subst.isEmpty = true) (w : Scalar) :
    Pair d d' (Resume q (ScopeAfter q [n] [n]) x y a b u v)
      (machine s x (.bind [some n] u::a) (.values [w]))
      (machine s z (resumeAt y (.bind [some n] v::b)) (.values [w])) := by
  let ks := Kont.bind [some n] v::b
  let env : Locals := (2,w)::z
  let k := Kont.pop 1::.restore y::ks
  have read : d'.step (machine s env k (.eval (.var 2))) =
      some (machine s env k (.values [w]),[]) := by rw [step_live live]; rfl
  have result := returnFrom (x := env) (y := y) (d := d') (a := ks) live [w] 1
  have ext : Extension q (ScopeAfter q [n] [n]) [(n,w)] [(n,w)] :=
    restored (Scope.tracks_table active) clean rfl (fun _ h => h)
      (by intro i hi; simp at hi; subst i; exact ⟨w,by simp,by simp⟩) (by simp)
  refine ⟨machine s ((n,w)::x) (.pop 1::a) (.eval u),machine s ((n,w)::y) (.pop 1::b) (.eval v),
    .one (letStep live w),?_,live,live,.success (.nextExpr (.frame ext))⟩
  exact (Silent.one (letStep live w)).then
    ((Silent.one read).then (result.then (.one (letStep live w))))

/-- All addresses and buffers are admitted, including out-of-range reads.
    The two evaluations use the same partial primitive and byte image. -/
theorem share (active : q.table ≠ []) (clean : q.subst.isEmpty = true)
    (bill : fs.all q.keepFee = true)
    (found : q.table.find? (·.name == id) = some (declaration id)) (n : Nat) (addr : UInt256)
    (u v : Expr) :
    Fragment q (ScopeAfter q [n] [n]) (source n fs addr u) (replacement n id fs addr v) u v where
  statement := rfl
  runs := by
    intro d d' table s live x y agree a b pre _
    let ka := Kont.bind [some n] u::a
    let kb := Kont.bind [some n] v::b
    let src := decode .buffer (.literal (.uint addr))
    let dst := decode (.var 0) (.var 1)
    let left := machine s x ka (.eval (Meters fs src))
    let right := machine s y (gather id addr kb) (.eval (Meters fs .buffer))
    have begin : d.step (machine s x a (.eval (source n fs addr u))) = some (left,[]) := by
      rw [step_live live]; rfl
    have path : Segment (language d') (Prepared s y b (replacement n id fs addr v) pre) [] right :=
      enter live pre
    have paired : Pair d d' (Resume q (ScopeAfter q [n] [n]) x y a b u v) left right := by
      apply firstPrices live agree bill
      intro t ready
      let env := frame t.memory addr
      let ks := resumeAt y kb
      have call := invoke (d := d') (id := id) (addr := addr) (y := y) (b := kb) ready
        (by rw [← table]; exact found)
      have l := evaluateWith (limit := 0) (d := d) true x ka ready src (by rfl)
      have r := evaluate (limit := 2) (d := d') env ks ready dst (by rfl)
      have same : readTerm (image t true) x src = compute env dst := by rfl
      rw [same] at l
      cases outcome : compute env dst with
      | none =>
        rw [outcome] at l
        obtain ⟨_,steps,running,bad⟩ := l
        exact ⟨_,_,steps,⟨0,.nil _⟩,running,ready,.stuck bad⟩
      | some w =>
        rw [outcome] at l r
        exact before l (call.then r) (deliver ready active clean w)
    obtain ⟨l,r,⟨_,steps⟩,⟨n,finish⟩,result⟩ := paired
    obtain ⟨m,start⟩ := path
    exact ⟨l,r,⟨_,Steps.cons begin steps⟩,⟨n+m,by simpa only [Nat.add_succ,List.nil_append] using start.append finish⟩,result⟩

end Decompiler.High.Outline.WordRead
