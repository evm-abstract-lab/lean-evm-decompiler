import Decompiler.High.Track.Rewrite
import Decompiler.High.Flow.ByteValues

/-!
Transfer buffer facts and demands through copies from calldata, code or
return data. Only the source of the slice is native. The three
indices must be simple. For strict slices a successful result must have
exactly the requested length. Preserve the contextual bounds check in
the original price list even if no copied byte is demanded.
-/
namespace Decompiler.High.Track.Erase
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Simplify
open private Decompiler.High.Simplify.Arrives.before Decompiler.High.Simplify.Arrives.chain
  Decompiler.High.Simplify.calculate from Decompiler.High.Simplify.Terms
open private Decompiler.High.Track.Fact.overlayResult Decompiler.High.Track.Fact.overlay
  Decompiler.High.Track.Fact.sliceSize from Decompiler.High.Track.Values

variable {src : ByteArray} {d : Document} {s : State} {x : Locals} {ks : List Kont}
  {rhs dst source off len e u : EvmLang.High.Expr} {through : Bool} {post : Need}

/-- A silent evaluation can also stop at a missing local or failed primitive. -/
private def Gives (d : Document) (s : State) (x : Locals) (e : EvmLang.High.Expr)
    (value : Option Scalar) : Prop :=
  ∀ ks, Arrives d (machine s x ks (.eval e)) (value.map fun v => machine s x ks (.values [v]))

private theorem collect {t rev more value z} (r : Ready src s) (first : Gives d s x e value)
    (next : ∀ v, value = some v → Arrives d (machine s x ks (.args t (v::rev) more)) z)
    (fail : value = none → z = none) :
    Arrives d (machine s x ks (.args t rev (e::more))) z := by
  let k := Kont.collect t rev more
  have start : d.step (machine s x ks (.args t rev (e::more))) =
      some (machine s x (k::ks) (.eval e),[]) := liveStep r rfl
  refine Decompiler.High.Simplify.Arrives.before start
    (Decompiler.High.Simplify.Arrives.chain (first (k::ks)) ?_ fail)
  intro v hit
  exact Decompiler.High.Simplify.Arrives.before (liveStep r rfl) (next v hit)

private def apply3 (op : String) (i j k : Option Scalar) : Option Scalar := do
  let a ← i
  let b ← j
  let c ← k
  oneValue op [] [a,b,c]

private theorem threeArgs {a b c : EvmLang.High.Expr} {i j k} {op : String}
    (r : Ready src s) (kind : unaryOutput op [] = true)
    (first : Gives d s x a i) (second : Gives d s x b j) (third : Gives d s x c k) :
    Gives d s x (.apply op [] [a,b,c]) (apply3 op i j k) := by
  intro ks
  have enter : d.step (machine s x ks (.eval (.apply op [] [a,b,c]))) =
      some (machine s x ks (.args (.prim op []) [] [a,b,c]),[]) := liveStep r rfl
  apply Decompiler.High.Simplify.Arrives.before enter
  refine collect r first ?_ (fun fail => by rw [apply3,fail]; rfl)
  intro av ha
  refine collect r second ?_ (fun fail => by rw [apply3,ha,fail]; rfl)
  intro bv hb
  refine collect r third ?_ (fun fail => by rw [apply3,ha,hb,fail]; rfl)
  intro cv hc
  rw [apply3,ha,hb,hc]
  exact Decompiler.High.Simplify.calculate r.live kind [av,bv,cv]

private def Frozen (source : EvmLang.High.Expr) : Prop :=
  ∀ {src s}, Ready src s → ∃ bytes : ByteArray, ∀ {d x} (m : ByteArray),
    Bytes.Eval d (changeMemory s m) x source (Bytes.snapshot bytes)

private def frozen? : (source : EvmLang.High.Expr) → Option (PLift (Frozen source))
  | .apply "evm.calldata" [] [] =>
    some ⟨fun {_ s} r => ⟨s.executionEnv.calldata,fun m => Bytes.calldata (ready r m)⟩⟩
  | .apply "evm.code" [] [] =>
    some ⟨fun {_ s} r => ⟨s.executionEnv.code,fun m => Bytes.code (ready r m)⟩⟩
  | .apply "evm.returndata" [] [] =>
    some ⟨fun {_ s} r => ⟨s.returnData,fun m => Bytes.returndata (ready r m)⟩⟩
  | _ => none

private def Fixed (e : EvmLang.High.Expr) (n : Nat) : Prop :=
  ∀ i, e = .literal (.uint i) → n = i.toNat

/-- A successful operand has the same numerical value in every buffer.
    Forward tracking can use facts about its actual lexical environment. -/
private def CopyIndex (x : Locals) (e : EvmLang.High.Expr) (p : UInt256) : Prop :=
  ∀ m, (fetch m x e).bind Scalar.numeric = some p

private theorem CopyIndex.fixed {p : UInt256} (h : CopyIndex x e p) : Fixed e p.toNat := by
  intro i eq
  subst e
  have same : some i = some p := h .empty
  cases same
  rfl

/-- Every successful assignment writes the same bytes at the same offset
    for every incoming buffer. Its physical size is the evaluated length. -/
private def Copies (rhs dst len : EvmLang.High.Expr) : Prop :=
  ∀ {src d s x ks}, Ready src s →
    Arrives d (machine s x ks (.eval (.setBuffer rhs))) none ∨
    ∃ (p n : UInt256) (data : ByteArray), CopyIndex x dst p ∧ CopyIndex x len n ∧ data.size = n.toNat ∧
      ∀ m b, Silent d (machine (changeMemory s m) x b (.eval (.setBuffer rhs)))
        (machine (changeMemory s (MachineState.writeBytes m data p.toNat)) x b (.values [.unit]))

private theorem strictLength {image address data : Scalar} {n : UInt256}
    (hit : oneValue "slice" [] [image,address,.uint n] = some data) :
    ∃ bytes : ByteArray, data = Bytes.snapshot bytes ∧ bytes.size = n.toNat := by
  have strict (xs : Octets) (p : UInt256) :
      oneValue "slice" [] [.bytes xs,.uint p,.uint n] =
        (Octets.strict xs p.toNat n.toNat).map Scalar.bytes := by
    have eval : pureValues "slice" [] [.bytes xs,.uint p,.uint n] =
        (do let values ← (do let bytes ← Octets.strict xs p.toNat n.toNat
                             return [Scalar.bytes bytes])
            guard ([Pure.Kind.bytes] = values.map Pure.ScalarKind)
            return values) := rfl
    unfold oneValue
    rw [eval]
    cases Octets.strict xs p.toNat n.toNat <;> rfl
  cases image <;> try contradiction
  case bytes xs =>
    cases address <;> try contradiction
    all_goals
      rename_i p
      change oneValue "slice" [] [.bytes xs,.uint p,.uint n] = _ at hit
      rw [strict] at hit
      cases h : Octets.strict xs p.toNat n.toNat with
      | none => rw [h] at hit; contradiction
      | some bytes =>
        rw [h] at hit
        cases hit
        exact ⟨⟨bytes.toArray⟩,by simp [Bytes.snapshot],
          by simpa [ByteArray.size] using (Octets.strict_exact h).2.2⟩

private def Slice (op : String) : Prop := op = "slice_zero_padded" ∨ op = "slice"

private theorem Slice.single {op} (rule : Slice op) : unaryOutput op [] = true := by
  rcases rule with rfl | rfl <;> rfl

private theorem Slice.exactLength {op} (rule : Slice op) {image address count data : Scalar}
    (hit : oneValue op [] [image,address,count] = some data) :
    ∃ n, count.numeric = some n ∧ ∃ bytes : ByteArray, data = Bytes.snapshot bytes ∧ bytes.size = n.toNat := by
  have numeric : ∃ n, count.numeric = some n ∧
      oneValue op [] [image,address,.uint n] = some data := by
    rcases rule with rfl | rfl
    all_goals
      cases image <;> try contradiction
      cases address <;> try contradiction
      all_goals
        cases count <;> try contradiction
        all_goals exact ⟨_,rfl,hit⟩
  obtain ⟨n,num,cut⟩ := numeric
  refine ⟨n,num,?_⟩
  rcases rule with rfl | rfl
  · exact Decompiler.High.Track.Fact.sliceSize cut
  · exact strictLength cut

private def slice? : (op : String) → Option (PLift (Slice op))
  | "slice_zero_padded" => some ⟨.inl rfl⟩
  | "slice" => some ⟨.inr rfl⟩
  | _ => none

private theorem copies {op : String} (rule : Slice op) (get : Frozen source) (pos : simple limit dst = true)
    (start : simple limit off = true) (count : simple limit len = true) :
    Copies (write dst (.apply op [] [source,off,len])) dst len := by
  intro src d s x ks r
  obtain ⟨bytes,read⟩ := get r
  let part := apply3 op (some (Bytes.snapshot bytes)) (compute x off) (compute x len)
  let result (m : ByteArray) := apply3 "overlay" (some (Bytes.snapshot m)) (compute x dst) part
  let term := write dst (.apply op [] [source,off,len])
  have eval (m : ByteArray) : Gives d (changeMemory s m) x term (result m) := by
    have active := ready r m
    have arg {e : EvmLang.High.Expr} (ok : simple limit e = true) :
        Gives d (changeMemory s m) x e (compute x e) := fun b => evaluate x b active.live e ok
    have cut : Gives d (changeMemory s m) x (.apply op [] [source,off,len]) part :=
      threeArgs active rule.single (read m) (arg start) (arg count)
    exact threeArgs active rfl (Bytes.buffer active) (arg pos) cut
  have enter (m b) : d.step (machine (changeMemory s m) x b (.eval (.setBuffer term))) =
      some (machine (changeMemory s m) x (.setBuffer::b) (.eval term),[]) := liveStep (ready r m) rfl
  cases hit : result s.memory with
  | none =>
    left
    have path := eval s.memory (.setBuffer::ks)
    rw [hit] at path
    exact Decompiler.High.Simplify.Arrives.before (enter s.memory ks) path
  | some out =>
    simp only [result,apply3,bind,Option.bind_some,Option.bind_eq_some_iff] at hit
    obtain ⟨i,offset,v,cut,answer⟩ := hit
    obtain ⟨p,data,num,value,_⟩ := Decompiler.High.Track.Fact.overlayResult (image := s.memory) answer
    have sliced := cut
    simp only [part,apply3,bind,Option.bind_some,Option.bind_eq_some_iff] at sliced
    obtain ⟨j,_,l,length,sliceHit⟩ := sliced
    obtain ⟨n,width,buf,equal,size⟩ := rule.exactLength sliceHit
    refine Or.inr ⟨p,n,data,?_,?_,?_,?_⟩
    · intro m
      exact Option.bind_eq_some_iff.mpr ⟨i,(stable _ none x dst pos).trans offset,num⟩
    · intro m
      exact Option.bind_eq_some_iff.mpr ⟨l,(stable _ none x len count).trans length,width⟩
    · rw [← recoverBytes data,← Scalar.bytes.inj (equal.symm.trans value),recoverBytes,size]
    · intro m b
      let out := MachineState.writeBytes m data p.toNat
      have success : result m = some (Bytes.snapshot out) := by
        unfold result apply3
        rw [offset,cut,value]
        cases i <;> try contradiction
        all_goals cases num; exact Decompiler.High.Track.Fact.overlay _ _ _
      have path := eval m (.setBuffer::b)
      rw [success] at path
      have finish : d.step (machine (changeMemory s m) x (.setBuffer::b) (.values [Bytes.snapshot out])) =
          some (machine (changeMemory s out) x b (.values [.unit]),[]) := by
        apply liveStep (ready r m)
        change some (machine (changeMemory s ⟨out.data.toList.toArray⟩) x b (.values [.unit]),[]) = _
        rw [recoverBytes]
      exact (Silent.one (enter m b)).then (Silent.then path (.one finish))

private structure Site (rhs : EvmLang.High.Expr) (accept : EvmLang.High.Expr → EvmLang.High.Expr → Bool) where
  dst : EvmLang.High.Expr
  len : EvmLang.High.Expr
  accepted : accept dst len = true
  valid : Copies rhs dst len

/-- Reject live copies before walking their operands on the erasure path.
    The traversal can then inspect those operands once when keeping them. -/
@[inline] private def site? (accept : EvmLang.High.Expr → EvmLang.High.Expr → Bool) :
    (rhs : EvmLang.High.Expr) → Option (Site rhs accept)
  | .apply "overlay" [] [.buffer,dst,.apply op [] [source,off,len]] => do
    let rule ← slice? op
    let get ← frozen? source
    if accepted : accept dst len then
      if ok : simple limit dst ∧ simple limit off ∧ simple limit len then
        return ⟨dst,len,accepted,copies rule.down get.down ok.1 ok.2.1 ok.2.2⟩
      else none
    else none
  | _ => none

private theorem keepCopy {pre : Need} (copy : Copies rhs dst len)
    (transfer : ∀ {m n p} {data : ByteArray}, Fixed dst p → Fixed len data.size → pre.holds m n →
      post.holds (MachineState.writeBytes m data p) (MachineState.writeBytes n data p)) :
    Keeps pre.holds true (.setBuffer rhs) (.setBuffer rhs) post.holds := by
  intro src d s m x a b r h _ after
  rcases copy (d := d) (x := x) (ks := a) r with ⟨_,path,live,bad⟩ | ⟨p,n,data,pos,count,size,steps⟩
  · exact Run.stopped (ready r m).live path live bad
  exact Run.silent
    (a := machine (changeMemory s (MachineState.writeBytes s.memory data p.toNat)) x a (.values [.unit]))
    (b := machine (changeMemory s (MachineState.writeBytes m data p.toNat)) x b (.values [.unit]))
    (ready r m).live r.live
    (steps s.memory a) (steps m b) (after rfl (ready r _) (transfer pos.fixed (size.symm ▸ count.fixed) h))

/-- Keep a copy with the original syntax. A nonempty literal write also
    supplies its overwritten interval to the suffix. -/
def keepExternal? (post : Need) (rhs : EvmLang.High.Expr) : Option (Edit true post (.setBuffer rhs)) := do
  let site ← site? (fun _ _ => true) rhs
  let ordinaryWrite := Edit.unmodified (post := post) (keepCopy site.valid (fun _ _ h => post.write h _ _))
  match hd : site.dst, hn : site.len with
  | .literal (.uint p), .literal (.uint n) =>
    if nonempty : 0 < n.toNat then
      return .same (post.before p.toNat n.toNat) (keepCopy site.valid (by
        intro m k addr data pos size h
        rw [pos p hd]
        exact post.supply data p.toNat (by rw [size n hn]; exact nonempty)
          (by rw [size n hn]; exact h)))
    else return ordinaryWrite
  | _,_ => return ordinaryWrite

/-- A dynamic length may extend arbitrarily far to the right. It still
    misses a padded view that ends at or before the destination. -/
private def invisible (d : Need) (dst len : EvmLang.High.Expr) : Bool :=
  (match d with
    | .view g => g.past ≤ g.first || match dst with
      | .literal (.uint p) => g.past ≤ p.toNat
      | _ => false
    | _ => false) || match len with
      | .literal (.uint n) => skips d dst n.toNat
      | _ => false

private theorem skipCopy {pre : Need} {m n : ByteArray} {p : Nat} {data : ByteArray}
    (ok : invisible pre dst len = true) (pos : Fixed dst p) (size : Fixed len data.size)
    (h : pre.holds m n) : pre.holds (MachineState.writeBytes m data p) n := by
  unfold invisible at ok
  rcases (Bool.or_eq_true _ _).mp ok with view | literal
  · split at view <;> try contradiction
    apply Need.skip h
    rcases (Bool.or_eq_true _ _).mp view with empty | beyond
    · simp [Need.misses,of_decide_eq_true empty]
    split at beyond <;> try contradiction
    rw [pos _ rfl]
    simp [Need.misses,of_decide_eq_true beyond]
  split at literal <;> try contradiction
  have width := size _ rfl
  unfold skips at literal
  rcases (Bool.or_eq_true _ _).mp literal with zero | apart
  · rw [MachineState.writeBytes,ite_eq_left (width.trans (eq_of_beq zero))]
    exact h
  split at apart <;> try contradiction
  exact Need.skip h data p (by rw [width,pos _ rfl]; exact apart)

private def Discard (pre : Need) (rhs : EvmLang.High.Expr) : Prop :=
  ∃ dst len, Copies rhs dst len ∧ invisible pre dst len = true

private def discard? (pre : Need) (rhs : EvmLang.High.Expr) : Option (PLift (Discard pre rhs)) := do
  let site ← site? (invisible pre) rhs
  return ⟨⟨_,_,site.valid,site.accepted⟩⟩

private theorem omitCopy {m : ByteArray} {a b : List Kont} (body : Edit through post u)
    (dead : Discard body.input rhs) (r : Ready src s) (h : body.input.holds s.memory m)
    (final : through = false → a = b)
    (resume : ∀ {t n vs}, through = true → Ready src t → post.holds t.memory n →
      Run d (machine t x a (.values vs)) (machine (changeMemory t n) x b (.values vs))) :
    Run d (machine s x (.next u::a) (.eval (.setBuffer rhs)))
      (machine (changeMemory s m) x b (.eval body.term)) := by
  obtain ⟨dst,len,copy,ok⟩ := dead
  rcases copy (d := d) (x := x) (ks := .next u::a) r with
    ⟨_,path,live,bad⟩ | ⟨p,n,data,pos,count,size,steps⟩
  · exact Run.stopped (ready r m).live path live bad
  let t := changeMemory s (MachineState.writeBytes s.memory data p.toNat)
  have rt : Ready src t := ready r _
  refine Run.left (a := machine t x (.next u::a) (.values [.unit]))
    (ready r m).live (steps s.memory _) ?_
  exact Run.left (a := machine t x a (.eval u)) (ready r m).live (.one (liveStep rt rfl))
    (body.correct rt (skipCopy ok pos.fixed (size.symm ▸ count.fixed) h) final resume)

/-- Remove a dead assignment in a sequence. Retain all charges
    in order at the first evaluated operand of the edited body. -/
def dropExternal? (body : Edit through post u) :
    (e : EvmLang.High.Expr) → Option (Edit through post (.seq e u))
  | .setBuffer rhs => do
    let dead ← discard? body.input rhs
    return .replace body.input body.term (.drop [] body.history) (by
      intro src d s m x a b r h final resume
      exact Run.left (a := machine s x (.next u::a) (.eval (.setBuffer rhs))) (ready r m).live
        (.one (liveStep r rfl)) (omitCopy body dead.down r h final resume)) rfl
  | .meter (fee::fees) (.setBuffer rhs) => do
    let dead ← discard? body.input rhs
    return .replace body.input (payFirst (fee::fees) body.term) (.drop (fee::fees) body.history) (by
      intro src d s m x a b r h final resume
      refine Run.left (a := machine s x (.next u::a) (.eval (.meter (fee::fees) (.setBuffer rhs))))
        (ready r m).live (.one (liveStep r rfl)) ?_
      refine insert (fs := fee::fees) r m ?_
      intro t active mem
      exact omitCopy body dead.down active (mem.symm ▸ h) final resume) rfl
  | _ => none

end Decompiler.High.Track.Erase
