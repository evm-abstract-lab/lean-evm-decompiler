import Decompiler.High.Flow.ByteValues

namespace Decompiler.High.Flow.Bytes

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured

private def paidWords : Expr := .apply "resource.paid_words" [] []
private def sizeExpr : Expr := .apply "*" [] [.literal (.uint 32),paidWords]

private theorem paidWords_eval {d src s env} (r : Ready src s) :
    Eval d s env paidWords (.uint s.activeWords) := by
  intro ks
  have enter : d.step (machine s env ks (.eval paidWords)) =
      some (machine s env ks (.args (.prim "resource.paid_words" []) [] []),[]) := liveStep r rfl
  exact (Silent.one enter).then (Silent.one (nativeStep (args := []) r (fun _ _ _ _ _ => rfl) rfl r.top))

private theorem size_eval {d src s env} (r : Ready src s) :
    Eval d s env sizeExpr (.uint (MachineState.msize s.toMachineState)) := by
  intro ks
  have enter : d.step (machine s env ks (.eval sizeExpr)) =
      some (machine s env ks (.args (.prim "*" []) [] [.literal (.uint 32),paidWords]),[]) := liveStep r rfl
  have unitSize : Eval d s env (.literal (.uint 32)) (.uint 32) := fun _ => Silent.one (liveStep r rfl)
  have mul : pureValues "*" [] [.uint 32,.uint s.activeWords] =
      some [.uint (MachineState.msize s.toMachineState)] := rfl
  exact (Silent.one enter).then ((evalArg r r unitSize).then ((evalArg r r (paidWords_eval r)).then
    (compute (rev := [.uint s.activeWords,.uint 32]) r mul)))

/-- MSIZE observes the high-water mark of paid expansion in bytes.
    The buffer may be shorter, including after a read of zero-padded bytes.
    Paying the fixed fee leaves every protected word unchanged. -/
def paidSizeFramed {src pc port cells} (rest : List Arg) (site : Dispatcher.Valid src pc .MSIZE none)
    (cap : rest.length+1 ≤ 1024) (id : Nat) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Framed src (pc+1) (.local id::rest) port cells) : Framed src pc rest port cells where
  body := .bind false [some id] (.meter [.fixed 2] sizeExpr) tail.body
  closes := by
    intro d s env ks vs r vals facts sc inside
    let lo := raw s pc vs
    let k := Kont.bind [some id] tail.body
    let work := Expr.meter [.fixed 2] sizeExpr
    have enter : d.step (machine s env ks (.eval (.bind false [some id] work tail.body))) =
        some (machine s env (k::ks) (.eval work),[]) := liveStep r rfl
    have room : vs.length+1 ≤ 1024 := argLength vals ▸ cap
    have source := instruction (vs := vs) r site room
    have high := feeStep (d := d) (env := env) (ks := k::ks) r 2 sizeExpr
    dsimp only at high
    have quiet : ∀ x y, operationEvents .MSIZE x y = [] := fun _ _ => rfl
    by_cases paid : 2 ≤ s.gasAvailable
    · let next := deduct s 2
      let v := MachineState.msize s.toMachineState
      have live : Ready src next := r.deduct 2
      have low : Osaka.next lo = raw next (pc+1) (v::vs) := by
        apply source.trans
        simp only [runOp,dite_eq_left (show Gas.baseCost .Osaka .MSIZE ≤ (raw s pc vs).gasAvailable from paid)]
        rfl
      have step := lowStep r low
      rw [instructionEvents r site,quiet,observeLive (live.raw (pc+1) (v::vs))] at step
      rw [ite_eq_left paid,observeLive (r.deduct 2)] at high
      have computed := size_eval (d := d) (env := env) live (k::ks)
      have bind : d.step (machine next env (k::ks) (.values [.uint v])) =
          some (machine next ((id,.uint v)::env) (.pop 1::ks) (.eval tail.body),[]) := liveStep live rfl
      exact Open.join ⟨0,Steps.one step⟩
        (scopes enter (scopes high (scopes (afterFee live) (computed.finish ⟨0,Steps.one bind⟩))))
        (tail.closes d next _ (.pop 1::ks) _ live (pushLocal fresh vals (v := v)) facts sc
          (sc.push (.uint v) inside safe))
    · have low : Osaka.next lo = fault lo := by
        apply source.trans
        simp only [runOp,dite_eq_right (show ¬ Gas.baseCost .Osaka .MSIZE ≤ (raw s pc vs).gasAvailable from paid)]
        rfl
      have step := lowStep r low
      rw [instructionEvents r site,quiet] at step
      rw [ite_eq_right paid] at high
      exact Open.join ⟨0,Steps.one step⟩ (scopes enter ⟨0,Steps.one high⟩)
        (Open.done (r.raw pc vs).faultDone r.faultDone)

def paidSize {src pc port} (rest : List Arg) (site : Dispatcher.Valid src pc .MSIZE none)
    (cap : rest.length+1 ≤ 1024) (id : Nat) (fresh : Fresh id rest) (safe : floor port ≤ id)
    (tail : Region src (pc+1) (.local id::rest) port) : Region src pc rest port :=
  (paidSizeFramed rest site cap id fresh safe (tail.frame [])).region

end Decompiler.High.Flow.Bytes
