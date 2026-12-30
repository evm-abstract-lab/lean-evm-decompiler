import Decompiler.High.Flow.IndexCases

/-! The sign of a retained operand can be propagated across a checked
    branch. Negating int256.min preserves its sign, so it gets an exact
    literal arm. Only the strictly negative, non-minimum interval can
    establish the nonnegative result of a modular subtraction. -/
namespace Decompiler.High.Flow.SignedBranch
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open ZeroBranch (advance)

def minimum : UInt256 := .ofNat (UInt256.size/2)

private theorem nonnegative {v : UInt256} (inside : Arg.inRange false v = true) :
    v.slt 0 = 0 := by
  have small : v.toNat < UInt256.size/2 := by simpa [Arg.inRange] using inside
  have zero : UInt256.toSignedNat 0 = 0 := rfl
  rw [UInt256.slt,zero]
  simp [UInt256.toSignedNat,small]
  rfl

private theorem localBinding {env id v} (read : Arg.word env (.local id) = some v) :
    env.lookup id = some (.uint v) := by
  cases found : env.lookup id with
  | none => simp [Arg.word,found] at read
  | some w => cases w <;> simp [Arg.word,found] at read <;> simp [read]

/-- An untaken negative test constrains the retained operand, including
    zero. A signed-negative input would give a nonzero comparison. -/
private theorem retained_nonnegative {env id v} (read : Arg.word env (.local id) = some v)
    (test : v.slt 0 = 0) : Arg.word env (.bounded id 0 (UInt256.size/2)) = some v := by
  apply Arg.bounded_word.mpr
  refine ⟨localBinding read,Nat.zero_le _,?_⟩
  by_cases small : v.toNat < UInt256.size/2
  · exact small
  · have bound : v.toNat < UInt256.size := v.val.isLt
    have negative : v.toSignedNat < 0 := by
      simp only [UInt256.toSignedNat,ite_eq_right small]
      omega
    rw [UInt256.slt,show UInt256.toSignedNat 0 = 0 from rfl,ite_eq_left negative] at test
    exact False.elim ((by decide : UInt256.ofNat 1 ≠ 0) test)

private theorem ordinary {v : UInt256} (lt : v.slt 0 ≠ 0) (diff : v ≠ minimum) :
    Arg.inRange true v = true := by
  have ne : v.toNat ≠ UInt256.size/2 := by
    intro eq
    exact diff (congrArg UInt256.mk (Fin.ext (show v.toNat = minimum.toNat from eq)))
  have large : ¬v.toNat < UInt256.size/2 := fun h => lt (nonnegative (by simp [Arg.inRange,h]))
  simp only [Arg.inRange,ite_true,decide_eq_true_eq]
  omega

private theorem positive_negation {v : UInt256} (inside : Arg.inRange true v = true) :
    Arg.inRange false (0-v) = true := by
  have large : UInt256.size/2 < v.toNat := by simpa [Arg.inRange] using inside
  have even : UInt256.size = 2*(UInt256.size/2) := by decide
  have bound : v.toNat < UInt256.size := v.val.isLt
  simp only [Arg.inRange,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  change ((UInt256.size-v.toNat)+0) % UInt256.size < UInt256.size/2
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def negate {src pc port} (id : Nat) (rest : List Arg)
    (site : Valid src pc .SUB none) (cap : rest.length+1 ≤ 1024)
    (fresh : Nat) (free : Fresh fresh rest) (safe : floor port ≤ fresh)
    (tail : Region src (pc+1) (.signed fresh false::rest) port) :
    Region src pc (.literal 0::.signed id true::rest) port :=
  calculationAs (binaryRule .sub).metered site [.literal 0,.signed id true] rest rfl
    (by change rest.length+1+1+1 ≤ 1024+2; omega) fresh free safe (.signed fresh false)
    (by
      intro env xs read
      rw [arguments_cons,arguments_cons] at read
      cases v : Arg.word env (.signed id true) <;>
        simp [v,show Arg.word env (.literal 0) = some 0 from rfl,show arguments env [] = some [] from rfl] at read
      rename_i x
      subst xs
      apply Arg.signed_word.mpr
      exact ⟨by simp [List.lookup],positive_negation (Arg.signed_word.mp v).2⟩) tail

/-- Release the sign marker after the repeated comparison. An ordinary
    join may now be used while retaining its proved numeric interval. -/
def plain : Arg → Arg
  | a@(.signed id _) => .bounded id (Bounds.interval a).1 (Bounds.interval a).2
  | a => a

def refined : Arg → Bool
  | .signed .. => true
  | _ => false

private theorem erase_read {env vs} (args : List Arg) (ok : arguments env args = some vs) :
    arguments env (args.map plain) = some vs := by
  induction args generalizing vs with
  | nil => exact ok
  | cons a rest ih =>
    rw [arguments_cons] at ok
    cases val : a.word env <;> simp [val] at ok
    cases tail : arguments env rest <;> simp [tail] at ok
    rename_i v ws
    subst vs
    have value : (plain a).word env = some v := by
      cases a with
      | signed => exact Arg.bounded_word.mpr ⟨(Arg.signed_word.mp val).1,Bounds.within val⟩
      | _ => exact val
    rw [List.map_cons,arguments_cons,value,ih tail]; rfl

def forget {src pc port} (args : List Arg) (tail : Region src pc (args.map plain) port) :
    Region src pc args port where
  body := tail.body
  closes := fun d s env ks vs r vals => tail.closes d s env ks vs r (erase_read args vals)

def foldTest {src pc port} (id : Nat) (rest : List Arg)
    (site : Valid src pc .SLT none) (cap : rest.length+1 ≤ 1024)
    (tail : Region src (pc+1) (.literal 0::rest) port) :
    Region src pc (.signed id false::.literal 0::rest) port :=
  wiring site (by change rest.length+1+1+1 ≤ 1024+2; omega) (fun _ _ => rfl)
    (fun s env vs _ read h => by
      rw [arguments_cons,arguments_cons] at read
      cases v : Arg.word env (.signed id false) <;>
        simp [v,show Arg.word env (.literal 0) = some 0 from rfl] at read
      cases more : arguments env rest <;> simp [more] at read
      rename_i x ws
      subst vs
      refine ⟨0::ws,by rw [arguments_cons,more]; rfl,?_⟩
      simp only [callOperation,stepF.compBit,State.consumeGas,raw,nonnegative (Arg.signed_word.mp v).2]
      rfl) tail


structure Site (src : ByteArray) (pc : UInt256) where
  invert : Valid src (pc+1) .ISZERO none
  test : ZeroBranch.Site src (pc+1)

/-- A negation followed by a backward call makes range specialization
    profitable. Only the checked comparisons establish the sign. -/
def at? {src} (g : SourceInfo src) (pc : UInt256) : Option (Site src pc) := do
  let ⟨(.Push op,some (dest,width)),site⟩ ← fetchSite? src (pc+1+1) | none
  let jumpPC := pc+1+1+UInt256.ofNat (width+1)
  guard (Context.negatedReturn? src jumpPC.toNat).isSome
  if ok : Valid src (pc+1) .ISZERO none ∧ op.width.val ≠ 0 ∧
      Valid src jumpPC .JUMPI none ∧ g.targets.accepts dest.toNat = true then
    return ⟨ok.1,op,dest,width,ok.2.1,site,ok.2.2.1,g.target ok.2.2.2⟩
  else none

private def signedTest (id : Nat) := Expr.apply "evm.slt" [] [.var id,.literal (.uint 0)]

private def branch (id : Nat) (yes low neg : Expr) :=
  Expr.branch (IndexCases.test (signedTest id) 0) yes
    (.branch (IndexCases.test (.var id) minimum) low neg)

private theorem choose {src s doc env ks id v} (r : Ready src s)
    (val : Arg.word env (.local id) = some v) (yes low neg : Expr) :
    Silent doc (machine s env ks (.eval (branch id yes low neg)))
      (machine s env ks (.eval (if v.slt 0 = 0 then yes else if v = minimum then low else neg))) := by
  have first : Bytes.Eval doc s env (signedTest id) (.uint (v.slt 0)) := by
    intro stack
    have reads : arguments env [.local id,.literal 0] = some [v,0] := by rw [arguments_cons,val]; rfl
    exact (primArgs (d := doc) (ks := stack) r "evm.slt" reads).then (Silent.one (liveStep r rfl))
  let rest := Expr.branch (IndexCases.test (.var id) minimum) low neg
  have pick := IndexCases.select (ks := ks) r first 0 yes rest
  by_cases zero : v.slt 0 = 0
  · rw [ite_eq_left zero] at pick ⊢; exact pick
  · rw [ite_eq_right zero] at pick ⊢
    exact pick.then (IndexCases.select r (Bytes.word r val) minimum low neg)

def lift {src pc port} (b : Site src pc) (id : Nat) (saved : Arg) (rest : List Arg)
    (site : Valid src pc .SLT none) (room : rest.length + 4 ≤ 1024)
    (yes : Region src b.test.addr (saved::.bounded id 0 (UInt256.size/2)::rest) port)
    (low : Region src (b.test.jumpPC+1) (saved::.literal minimum::rest) port)
    (neg : Region src (b.test.jumpPC+1) (saved::.signed id true::rest) port) :
    Region src pc (.local id::.literal 0::saved::.local id::rest) port where
  body := prependFee (.fixed 3) (prependFee (.fixed 3) (prependFee (.fixed (Gas.baseCost .Osaka (.Push b.test.push)))
    (prependFee (.fixed 10) (branch id yes.body low.body neg.body))))
  closes := by
    intro doc s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons,arguments_cons,arguments_cons] at vals
    cases val : Arg.word env (.local id) <;> simp [val,show Arg.word env (.literal 0) = some 0 from rfl] at vals
    cases sv : saved.word env <;> simp [sv] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v u ws
    subst vs
    have size : ws.length+4 ≤ 1024 := argLength rv ▸ room
    let cmp := v.slt 0
    let flag := cmp.isZero
    let r₁ := r.deduct 3
    let r₂ := r₁.deduct 3
    let r₃ := r₂.deduct (Gas.baseCost .Osaka (.Push b.test.push))
    let r₄ := r₃.deduct 10
    refine advance r site (by change ws.length+1+1+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (pc+1) (cmp::u::v::ws) (fun _ => rfl) ⟨0,.nil _⟩ ?_
    refine advance r₁ b.invert (by change ws.length+1+1+1+1 ≤ 1024+1; omega)
      (fun _ _ => rfl) (pc+1+1) (flag::u::v::ws) (fun _ => rfl) ⟨0,.nil _⟩ ?_
    refine advance r₂ b.test.literal (by change ws.length+1+1+1+1 ≤ 1024; omega)
      (fun _ _ => rfl) b.test.jumpPC (b.test.addr::flag::u::v::ws)
      (paidPush b.test.push _ b.test.addr (b.test.width+1) (by simp [b.test.positive]) _ _ _) ⟨0,.nil _⟩ ?_
    refine advance r₃ b.test.branch (by change ws.length+1+1+1+1+0 ≤ 1024+2; omega)
      (fun _ _ => rfl) (if cmp = 0 then b.test.addr else b.test.jumpPC+1) (u::v::ws)
      ?_ (choose r₄ val yes.body low.body neg.body) ?_
    · intro paid
      have dest : Decode.isValidJumpDest s.executionEnv.code b.test.addr.toNat = true := r.code ▸ b.test.target
      simp only [callOperation,stepF.stackMemFlow,State.consumeGas,raw,deduct,flag,UInt256.isZero,dest,ite_true]
      by_cases zero : cmp = 0
      · rw [ite_eq_left zero,zero]; rfl
      · have ne : cmp.toNat ≠ 0 := fun h => zero (congrArg UInt256.mk (Fin.ext h))
        rw [ite_eq_right ne,ite_eq_right zero]; rfl
    · by_cases zero : v.slt 0 = 0
      · rw [ite_eq_left zero,ite_eq_left zero]
        have keep : arguments env (saved::.bounded id 0 (UInt256.size/2)::rest) = some (u::v::ws) := by
          rw [arguments_cons,arguments_cons,sv,retained_nonnegative val zero,rv]; rfl
        exact yes.closes doc _ env ks _ r₄ keep sc inside
      · rw [ite_eq_right zero,ite_eq_right zero]
        split
        · rename_i atMin
          subst v
          have keep : arguments env (saved::.literal minimum::rest) = some (u::minimum::ws) := by
            rw [arguments_cons,arguments_cons,sv,rv]; rfl
          exact low.closes doc _ env ks _ r₄ keep sc inside
        · rename_i other
          have fact : Arg.word env (.signed id true) = some v :=
            Arg.signed_word.mpr ⟨localBinding val,ordinary zero other⟩
          have keep : arguments env (saved::.signed id true::rest) = some (u::v::ws) := by
            rw [arguments_cons,arguments_cons,sv,fact,rv]; rfl
          exact neg.closes doc _ env ks _ r₄ keep sc inside

/-- Variant with no scratch word and no inversion after SLT. An operand
    below the condition still aliases the tested value. The forward edge
    leads to the negating call and the fallthrough is nonnegative. -/
def direct {src pc port} (b : ZeroBranch.Site src pc) (id : Nat) (rest : List Arg)
    (site : Valid src pc .SLT none) (room : rest.length + 3 ≤ 1024)
    (yes : Region src (b.jumpPC+1) (.bounded id 0 (UInt256.size/2)::rest) port)
    (low : Region src b.addr (.literal minimum::rest) port)
    (neg : Region src b.addr (.signed id true::rest) port) :
    Region src pc (.local id::.literal 0::.local id::rest) port where
  body := prependFee (.fixed 3) (prependFee (.fixed (Gas.baseCost .Osaka (.Push b.push)))
    (prependFee (.fixed 10) (branch id yes.body low.body neg.body)))
  closes := by
    intro doc s env ks vs r vals sc inside
    rw [arguments_cons,arguments_cons,arguments_cons] at vals
    cases val : Arg.word env (.local id) <;>
      simp [val,show Arg.word env (.literal 0) = some 0 from rfl] at vals
    cases rv : arguments env rest <;> simp [rv] at vals
    rename_i v ws
    subst vs
    have size : ws.length + 3 ≤ 1024 := argLength rv ▸ room
    let cmp := v.slt 0
    let r₁ := r.deduct 3
    let r₂ := r₁.deduct (Gas.baseCost .Osaka (.Push b.push))
    let r₃ := r₂.deduct 10
    refine advance r site (by change ws.length+1+1+1+1 ≤ 1024+2; omega)
      (fun _ _ => rfl) (pc+1) (cmp::v::ws) (fun _ => rfl) ⟨0,.nil _⟩ ?_
    refine advance r₁ b.literal (by change ws.length+1+1+1 ≤ 1024; omega)
      (fun _ _ => rfl) b.jumpPC (b.addr::cmp::v::ws)
      (paidPush b.push _ b.addr (b.width+1) (by simp [b.positive]) _ _ _) ⟨0,.nil _⟩ ?_
    refine advance r₂ b.branch (by change ws.length+1+1+1+0 ≤ 1024+2; omega)
      (fun _ _ => rfl) (if cmp = 0 then b.jumpPC+1 else b.addr) (v::ws)
      ?_ (choose r₃ val yes.body low.body neg.body) ?_
    · intro paid
      have dest : Decode.isValidJumpDest s.executionEnv.code b.addr.toNat = true := r.code ▸ b.target
      simp only [callOperation,stepF.stackMemFlow,State.consumeGas,raw,deduct,dest,ite_true]
      by_cases zero : cmp = 0
      · rw [zero]; rfl
      · have ne : cmp.toNat ≠ 0 := fun h => zero (congrArg UInt256.mk (Fin.ext h))
        rw [ite_eq_right ne,ite_eq_right zero]
    · by_cases zero : v.slt 0 = 0
      · rw [ite_eq_left zero,ite_eq_left zero]
        exact yes.closes doc _ env ks _ r₃ (by rw [arguments_cons,retained_nonnegative val zero,rv]; rfl) sc inside
      · rw [ite_eq_right zero,ite_eq_right zero]
        split
        · rename_i atMin
          subst v
          exact low.closes doc _ env ks _ r₃ (by rw [arguments_cons,rv]; rfl) sc inside
        · rename_i other
          have fact : Arg.word env (.signed id true) = some v :=
            Arg.signed_word.mpr ⟨localBinding val,ordinary zero other⟩
          exact neg.closes doc _ env ks _ r₃ (by rw [arguments_cons,fact,rv]; rfl) sc inside

/-- Both branch polarities expose the same three cases and can share a
    caller's continuation. The comparison itself is checked by the lift. -/
structure Split (src : ByteArray) (pc : UInt256) (slots : List Arg) where
  positive : UInt256
  negative : UInt256
  yesArgs : List Arg
  lowArgs : List Arg
  negArgs : List Arg
  rest : List Arg
  leading : List DecompilerBase.Formal.Row
  jump : UInt256
  lift : ∀ {port}, Region src positive yesArgs port → Region src negative lowArgs port →
    Region src negative negArgs port → Region src pc slots port

def split? {src} (graph : SourceInfo src) (pc : UInt256) (slots : List Arg)
    (site : Valid src pc .SLT none) : Option (Split src pc slots) := do
  let row := sourceRow src pc .SLT
  match eq : slots with
  | .local id::.literal z::args =>
    if zero : z = 0 then
      match named : args with
      | saved::.local again::rest =>
        if good : again = id ∧ rest.length+4 ≤ 1024 then
          if let some b := at? graph pc then
            let leading := [row,sourceRow src (pc+1) .ISZERO,sourceRow src (pc+1+1) (.Push b.test.push)]
            return ⟨b.test.addr,b.test.jumpPC+1,saved::.bounded id 0 (UInt256.size/2)::rest,
              saved::.literal minimum::rest,saved::.signed id true::rest,rest,leading,b.test.jumpPC,
              fun yes low neg => by
                rw [eq,zero,named,good.1]
                exact lift b id saved rest site good.2 yes low neg⟩
      | _ => pure ()
      match named : args with
      | .local again::rest =>
        if good : again = id ∧ rest.length+3 ≤ 1024 then
          let b ← ZeroBranch.site? graph pc
          guard (Context.takenNegation? src b.jumpPC.toNat b.addr.toNat).isSome
          return ⟨b.jumpPC+1,b.addr,.bounded id 0 (UInt256.size/2)::rest,
            .literal minimum::rest,.signed id true::rest,rest,[row,sourceRow src (pc+1) (.Push b.push)],b.jumpPC,
            fun yes low neg => by
              rw [eq,zero,named,good.1]
              exact direct b id rest site good.2 yes low neg⟩
      | _ => pure ()
  | _ => pure ()
  none

end Decompiler.High.Flow.SignedBranch
