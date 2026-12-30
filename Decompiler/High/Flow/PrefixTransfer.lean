import Decompiler.High.Flow.Routes

/-!
Split the bank into a tag, a preserved prefix, the new operands and
unused registers. Every right-hand side is evaluated before the first
assignment. The prefix still supplies real EVM operands, so lexical
stability is required independently of the shape of the output tuple.
-/
namespace Decompiler.High.Flow.Routes.Window
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured Loops

variable {g : Group}

private def untouched (w : Window g) := List.range' (1+w.width) (g.width-w.width)

private theorem splitNames (w : Window g) :
    List.range' 1 g.width = w.held ++ (w.changed ++ w.untouched) := by
  have fit := w.fits
  have inside := w.within
  unfold held changed untouched
  rw [show 1+w.width = 1+w.keep+(w.width-w.keep) by omega,
    List.range'_append_1,List.range'_append_1]
  rw [show w.keep + (w.width-w.keep+(g.width-w.width)) = g.width by omega]

private theorem divide (w : Window g) (tag : UInt256) {kept xs : List UInt256}
    (a : w.keep = kept.length) (b : w.width-w.keep = xs.length) (ys : List UInt256) :
    locals g.layout.names (tag :: (kept ++ (xs ++ ys))) =
      (0,.uint tag)::(locals w.held kept ++ (locals w.changed xs ++ locals w.untouched ys)) := by
  have ha : w.held.length = (kept.map Scalar.uint).length := by simp [held,a]
  have hb : w.changed.length = (xs.map Scalar.uint).length := by simp [changed,b]
  change locals (List.range' 0 (g.width+1)) _ = _
  rw [List.range'_succ,Nat.zero_add,w.splitNames]
  simp only [locals,List.map_cons,List.map_append,List.zip_cons_cons,List.zip_append ha,
    List.zip_append hb]

private theorem readLocals {ns : List Nat} {vs : List UInt256} {env : Locals}
    (size : ns.length = vs.length)
    (reads : ∀ i v, (i,Scalar.uint v) ∈ locals ns vs → env.lookup i = some (.uint v)) :
    arguments env (ns.map Arg.local) = some vs := by
  induction ns generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons n ns ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have head := reads n v (List.mem_cons_self ..)
      have tail := ih (Nat.succ.inj size) (fun i y mem => reads i y (List.mem_cons_of_mem _ mem))
      rw [List.map_cons,arguments_cons,tail]
      simp [Arg.word,head]

theorem heldWords (w : Window g) (tag : UInt256) (bank : List UInt256) (env : Locals)
    (size : g.width = bank.length) :
    arguments (locals g.layout.names (tag::bank)++env) w.port.saved.args =
      some (bank.take w.keep) := by
  have fit := w.fits
  have inside := w.within
  have len : w.held.length = (bank.take w.keep).length := by
    simp only [held,List.length_range',List.length_take]; omega
  change arguments _ (w.held.map Arg.local) = _
  apply readLocals len
  intro i v mem
  have full : g.layout.names.length = (tag::bank).length := by simp [Group.length,size]
  apply boundLookup full g.layout.distinct env
  change (i,Scalar.uint v) ∈ (List.range' 0 (g.width+1)).zip ((tag::bank).map Scalar.uint)
  rw [List.range'_succ,Nat.zero_add,w.splitNames,List.map_cons,List.zip_cons_cons]
  apply List.mem_cons_of_mem
  rw [← List.take_append_drop w.keep bank]
  rw [List.map_append,List.zip_append (len.trans (List.length_map (f := Scalar.uint)).symm)]
  exact List.mem_append_left _ mem

private theorem clear (w : Window g) (kept : List UInt256) (size : w.keep = kept.length) :
    ∀ n ∈ w.layout.names, n ∉ (locals w.held kept).map Prod.fst := by
  have len : w.held.length = kept.length := by simp [held,size]
  rw [keys len]
  intro n mem hit
  obtain ⟨start,stop⟩ := List.mem_range'_1.mp hit
  change n ∈ 0::w.changed at mem
  rcases List.mem_cons.mp mem with rfl|mem
  · omega
  · have more := (List.mem_range'_1.mp mem).1
    omega

private theorem changedSize (w : Window g) : w.changed.length = w.width-w.keep := by
  simp [changed]

private theorem tagBank (w : Window g) : w.layout.temps = (g.width+1)::w.temps := by
  change List.range' (g.width+1) (w.width-w.keep+1) = _
  rw [List.range'_succ]
  rfl

/-- Write the contiguous changed interval before updating the control
    register. When only the tag changes, no temporary binding is needed. -/
private theorem applyLatch {d src s} (w : Window g) (ready : Ready src s)
    (env : Locals) (ks : List Kont) (tag dest : UInt256) (prefixWords old next : List UInt256)
    (heldSize : w.keep = prefixWords.length)
    (oldSize : w.width-w.keep = old.length) (nextSize : w.width-w.keep = next.length) :
    let gap := locals w.held prefixWords
    Silent d (machine s ((0,.uint tag)::(gap ++ (locals w.changed old ++ env)))
        (w.latch::ks) (.values (yielded (dest::next))))
      (machine s ((0,.uint dest)::(gap ++ (locals w.changed next ++ env))) ks (.values [.unit])) := by
  intro gap
  unfold latch
  split
  · rename_i eq
    obtain rfl : next = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : old = [] := List.length_eq_zero_iff.mp (by omega)
    exact Silent.one (writeTag ready ks [] _ tag dest (by simp))
  let temps := w.layout.temps
  let loaded := locals temps (dest::next)
  let stack := Kont.pop temps.length::ks
  let base := (0,Scalar.uint tag)::gap
  let after := Expr.assign 0 (.var (g.width+1))
  let tail := gap ++ (locals w.changed next ++ env)
  have amount : temps.length = (dest::next).length :=
    w.layout.tempShape.symm.trans (by rw [w.length,nextSize,List.length_cons])
  have keys' : loaded.map Prod.fst = temps := keys amount
  have loadedCount : loaded.length = temps.length := locals_length amount
  have stored (n v) (mem : (n,Scalar.uint v) ∈ loaded) : loaded.lookup n = some (.uint v) :=
    readAt (keys'.symm ▸ w.layout.tempDistinct) mem
  have noTag : 0 ∉ loaded.map Prod.fst := by
    rw [keys']
    exact w.layout.separate 0 (List.mem_cons_self ..)
  have available : ∀ n ∈ w.changed, n ∉ (loaded ++ base).map Prod.fst := by
    intro n mem
    have apart := w.layout.separate n (List.mem_cons_of_mem _ mem)
    have clean := w.clear _ heldSize n (List.mem_cons_of_mem _ mem)
    have positive := (List.mem_range'_1.mp mem).1
    have nz : n ≠ 0 := by omega
    simp [keys',base,gap,temps,apart,clean,nz]
  have holds (n v) (mem : (n,Scalar.uint v) ∈ locals w.temps next) :
      (loaded ++ base).lookup n = some (.uint v) := by
    apply readTail
    apply stored
    unfold loaded temps
    rw [w.tagBank]
    exact List.mem_cons_of_mem _ mem
  have same : w.changed.length = w.temps.length := by simp [changed,Window.temps]
  have moves := writeWords (d := d) ready after stack env w.changed w.temps old next
    (loaded++base) same (w.changedSize.trans oldSize) (w.changedSize.trans nextSize)
    (List.nodup_range' 1) available holds
  have bind := bindWordsStep (d := d) (ks := ks)
    (env := (0,.uint tag)::(gap ++ (locals w.changed old ++ env)))
    ready temps (dest::next) w.commit amount
  let before := loaded++(0,Scalar.uint tag)::tail
  have read : before.lookup (g.width+1) = some (.uint dest) := by
    apply readTail
    apply stored
    unfold loaded temps
    rw [w.tagBank]
    exact List.mem_cons_self ..
  have a : d.step (machine s before stack (.eval after)) =
      some (machine s before (.assign 0::stack) (.eval (.var (g.width+1))),[]) := liveStep ready rfl
  have b : d.step (machine s before (.assign 0::stack) (.eval (.var (g.width+1)))) =
      some (machine s before (.assign 0::stack) (.values [.uint dest]),[]) := by
    apply liveStep ready
    change (do let v ← before.lookup (g.width+1); some (machine s before _ (.values [v]),[])) = _
    rw [read]; rfl
  have c := writeTag (d := d) ready stack loaded tail tag dest noTag
  have restore : d.step (machine s (loaded++(0,.uint dest)::tail) stack (.values [.unit])) =
      some (machine s ((0,.uint dest)::tail) ks (.values [.unit]),[]) := by
    apply liveStep ready
    change some (machine s ((loaded++(0,Scalar.uint dest)::tail).drop temps.length) ks (.values [.unit]),[]) = _
    rw [← loadedCount,List.drop_left]
  apply (Silent.one bind).then
  have done := (Silent.one a).then ((Silent.one b).then ((Silent.one c).then (.one restore)))
  simp only [List.append_assoc,base,List.cons_append] at moves
  exact moves.then done


theorem preserveTail {d src s} (w : Window g) (program : Expr) (ready : Ready src s)
    (env : Locals) (ks : List Kont) (tag dest : UInt256) (bank next : List UInt256)
    (oldSize : g.width = bank.length) (nextSize : w.width-w.keep = next.length) :
    Silent d (machine s (locals g.layout.names (tag::bank)++env)
        (w.latch::.next .nextIter::.boundary (.repeatBody program)::ks) (.values (yielded (dest::next))))
      (machine s (locals g.layout.names (dest::(bank.take w.keep ++ (next ++ bank.drop w.width)))++env)
        ks (.runLoop (.repeatBody program))) := by
  have fit := w.fits
  have inside := w.within
  let prefixWords := bank.take w.keep
  let previous := (bank.drop w.keep).take (w.width-w.keep)
  have len : w.keep = prefixWords.length := by
    simp only [prefixWords,List.length_take]; omega
  have oldLen : w.width-w.keep = previous.length := by
    simp only [previous,List.length_take,List.length_drop]; omega
  have split := w.divide tag len oldLen (bank.drop w.width)
  have full : prefixWords ++ (previous ++ bank.drop w.width) = bank := by
    have suffix : bank.drop w.width = (bank.drop w.keep).drop (w.width-w.keep) := by
      rw [List.drop_drop, Nat.add_sub_of_le inside]
    rw [suffix]
    simp only [previous,prefixWords,List.take_append_drop]
  rw [full] at split
  let final := locals w.untouched (bank.drop w.width)++env
  let destEnv := (0,Scalar.uint dest)::(locals w.held prefixWords ++ (locals w.changed next ++ final))
  let boundary := Kont.boundary (.repeatBody program)::ks
  have take : d.step (machine s destEnv (.next .nextIter::boundary) (.values [.unit])) =
      some (machine s destEnv boundary (.eval .nextIter),[]) := liveStep ready rfl
  have go : d.step (machine s destEnv boundary (.eval .nextIter)) =
      some (machine s destEnv boundary (.transfer none),[]) := liveStep ready rfl
  have start : d.step (machine s destEnv boundary (.transfer none)) =
      some (machine s destEnv ks (.runLoop (.repeatBody program)),[]) := liveStep ready rfl
  rw [split,w.divide dest len nextSize]
  simp only [List.cons_append,List.append_assoc]
  apply (w.applyLatch ready final (.next .nextIter::boundary) tag dest _ _ _ len oldLen nextSize).then
  exact (Silent.one take).then ((Silent.one go).then (.one start))

end Decompiler.High.Flow.Routes.Window
