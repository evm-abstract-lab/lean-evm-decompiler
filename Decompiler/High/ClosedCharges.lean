import Batteries.Tactic.OpenPrivate
import Decompiler.High.Pure
import Decompiler.High.Track.Run
import Decompiler.High.Flow.Primitive
import DecompilerBase.Formal.Derive

/-!
The straight-line evaluator certifies exact costs. Keep the amount at
each checkpoint, and expose the range whenever the evaluation actually
increases the number of paid words. The final expression is required to
be independent of that private counter. In particular a GAS or MSIZE
sample cannot be moved through the payment sequence.
-/
namespace Decompiler.High.ClosedCharges
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Flow Track
open DecompilerBase.Formal (Local Row Op)
open private Decompiler.High.exitArg from Decompiler.High.Pure

private def change (s : State) (w : UInt256) : State := {s with activeWords := w}

private theorem ready {src s} (r : Ready src s) (w : UInt256) : Ready src (change s w) :=
  ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩

private def Final (e : EvmLang.High.Expr) : Prop :=
  ∀ {src d s}, Ready src s → ∀ w, Run d
    (machine s [] [] (.eval e)) (machine (change s w) [] [] (.eval e))

private theorem finish {src d s} (r : Ready src s) (w : UInt256) (name : String)
    (args : List Scalar) (outcome : HaltKind) (bytes : ByteArray)
    (exits : outcome ≠ .Running) (enters : EntersPrimitive name)
    (step : ∀ t, let u := {t with halt := outcome,hReturn := bytes}
      native name args t = some (u,[],observeExit u)) :
    Run d (machine s [] [] (.args (.prim name []) args.reverse []))
      (machine (change s w) [] [] (.args (.prim name []) args.reverse [])) := by
  have endAt : State.isDone {s with halt := outcome,hReturn := bytes} = true := by
    cases outcome <;> first | contradiction | simp [State.isDone,State.isHalted,State.isRunning,r.top]
  exact Run.step (nativeStep r enters (step s) r.top)
    (nativeStep (ready r w) enters (step _) r.top) (Run.endAt endAt endAt)

private theorem output {e : EvmLang.High.Expr} {data : Octets}
    (hit : evalPure e = some (.bytes data)) (name : String)
    (ok : name = "return" ∨ name = "revert") : Final (.apply name [] [e]) := by
  intro src d s r w
  refine Run.silent (a := machine s [] [] (.args (.prim name []) [.bytes data] []))
    (b := machine (change s w) [] [] (.args (.prim name []) [.bytes data] []))
    (ready r w).live r.live
    (Decompiler.High.exitArg hit d s r.running name)
    (Decompiler.High.exitArg hit d _ (ready r w).running name) ?_
  rcases ok with rfl | rfl
  · exact finish r w "return" [.bytes data] .Returned ⟨data.toArray⟩ (by intro fail; contradiction)
      (by intro _ _ _ _ _; rfl) (fun _ => rfl)
  · exact finish r w "revert" [.bytes data] .Reverted ⟨data.toArray⟩ (by intro fail; contradiction)
      (by intro _ _ _ _ _; rfl) (fun _ => rfl)

private def final? : (e : EvmLang.High.Expr) → Option (PLift (Final e))
  | .apply "stop" [] [] => some ⟨by
    intro src d s r w
    exact Run.step (liveStep r rfl) (liveStep (ready r w) rfl)
      (finish r w "stop" [] .Success .empty (by intro fail; contradiction)
        (by intro _ _ _ _ _; rfl) (fun _ => rfl))⟩
  | .apply name [] [e] => do
    if ok : name = "return" ∨ name = "revert" then
      match hit : evalPure e with
      | some (.bytes data) => return ⟨output hit name ok⟩
      | _ => none
    else none
  | _ => none

/-- Compare individual prices before applying their effects. Equality
    of sums alone would miss the first unaffordable checkpoint. -/
def matchesPrices (w : UInt256) : List Fee → List Fee → Bool
  | [],[] => true
  | .fixed cost::old,f::rest =>
    match f.quote [] w.toNat with
    | some (actual,n) => cost == actual && matchesPrices (.ofNat n) old rest
    | none => false
  | _,_ => false

private theorem payment {d : Document} {src s cost words fee} (r : Ready src s)
    (hit : Fee.quote [] s.activeWords.toNat fee = some (cost,words)) (fs : List Fee) (body : EvmLang.High.Expr) :
    let t := pay s cost words
    d.step (machine s [] [] (.eval (.meter (fee::fs) body))) =
      some (machine t [] [] (.eval (.meter fs body)),observeExit t) := by
  rw [Simplify.step_live r.live]
  change (do let t ← charge [] s fee
             some (machine t [] [] (.eval (.meter fs body)),observeExit t)) = _
  rw [charge_of_quote hit]
  rfl

private theorem preserve {w : UInt256} {old new : List Fee} {body}
    (same : matchesPrices w old new = true) (last : Final body) :
    ∀ {src d s}, Ready src s → Run d (machine s [] [] (.eval (.meter old body)))
      (machine (change s w) [] [] (.eval (.meter new body))) := by
  induction old generalizing w new with
  | nil =>
    cases new with
    | nil =>
      intro src d s r
      exact Run.step (liveStep r rfl) (liveStep (ready r w) rfl) (last r w)
    | cons => contradiction
  | cons f old ih =>
    cases new with
    | nil => cases f <;> contradiction
    | cons fee rest =>
      cases f <;> try contradiction
      rename_i cost
      rw [matchesPrices] at same
      cases hit : fee.quote [] w.toNat with
      | none => simp [hit] at same
      | some pair =>
        obtain ⟨actual,n⟩ := pair
        simp only [hit,Bool.and_eq_true,beq_iff_eq] at same
        obtain ⟨rfl,tail⟩ := same
        intro src d s r
        have left := payment (d := d) (fee := .fixed cost) (cost := cost)
          (words := s.activeWords.toNat) r rfl old body
        have right := payment (d := d) (ready r w) hit rest body
        by_cases ok : cost ≤ s.gasAvailable
        · have paid : cost ≤ (change s w).gasAvailable := ok
          simp only [pay,ite_eq_left ok] at left
          simp only [pay,ite_eq_left paid] at right
          let t := pay s cost s.activeWords.toNat
          have live : Ready src t := by
            simp only [t,pay,ite_eq_left ok]
            exact ⟨r.running,r.top,r.code,r.osaka,r.inactive⟩
          have later := ih tail (d := d) live
          simp only [t,change,pay,ite_eq_left ok] at later
          exact Run.step left right later
        · have failed : ¬cost ≤ (change s w).gasAvailable := ok
          simp only [pay,ite_eq_right ok] at left
          simp only [pay,ite_eq_right failed] at right
          have stopped : State.isDone {s with halt := .Exception .OutOfGas} = true := by
            simp [State.isDone,State.isHalted,State.isRunning,r.top]
          exact Run.step left right (Run.endAt stopped stopped)

private def after (op : DecompilerBase.Formal.Effect) : Local :=
  match op.change with
  | .more t | .exit t _ => t

/-- A proposed payment is about a physical source instruction, with
    the exact cost and the exact post-payment extent at that point. -/
inductive Prices (src : ByteArray) : Local → List Row → List Fee → Prop where
  | nil (k) : Prices src k [] []
  | step {k f op rows fees} (site : DecompilerBase.Formal.Site src k)
      (run : DecompilerBase.Formal.effect? k site.imm site.op = some op)
      (quoted : Fee.quote [] k.words.toNat f = some (op.cost,(after op).words.toNat))
      (more : Prices src (after op) rows fees) :
      Prices src k (site.row op.cost::rows) (f::fees)

theorem Prices.sameCost {src k rows fees} (ok : Prices src k rows fees) :
    matchesPrices k.words (rows.map fun r => Fee.fixed r.cost) fees = true := by
  induction ok with
  | nil => rfl
  | @step k f op rows fees site run quoted more ih =>
    have canon (w : UInt256) : UInt256.ofNat w.toNat = w := by
      simp [UInt256.ofNat,UInt256.toNat]
    rw [List.map_cons,matchesPrices,quoted]
    simp [DecompilerBase.Formal.Site.row,canon,ih]

private def actionPrice (k : Local) (op : Op) (step : DecompilerBase.Formal.Effect) : Fee :=
  if k.words == (after step).words then .fixed step.cost else
  match op,k.stack with
  | .store,p::_ | .load,p::_ => .memory 3 (.const p.toNat) (.const 32) 0
  | .store8,p::_ => .memory 3 (.const p.toNat) (.const 1) 0
  | .copy,dst::src::n::_ => .ranges 3 (.const dst.toNat) (.const src.toNat) (.const n.toNat) 3
  | .hash,p::n::_ => .memory 30 (.const p.toNat) (.const n.toNat) 6
  | .ret,p::n::_ | .rev,p::n::_ => .memory 0 (.const p.toNat) (.const n.toNat) 0
  | _,_ => .fixed step.cost

private def recover (src : ByteArray) (k : Local) :
    (rows : List Row) → Option {fees : List Fee // Prices src k rows fees}
  | [] => some ⟨[],.nil _⟩
  | row::rows => do
    let site ← DecompilerBase.Formal.site? src k
    let ⟨op,run⟩ ← (DecompilerBase.Formal.effect? k site.imm site.op).attach
    let f := actionPrice k site.op op
    if ok : row = site.row op.cost ∧ f.quote [] k.words.toNat = some (op.cost,(after op).words.toNat) then
      let ⟨fees,more⟩ ← recover src (after op) rows
      return ⟨f::fees,by rw [ok.1]; exact .step site run ok.2 more⟩
    else none
termination_by structural rows => rows

private def touches (r : Row) : Bool :=
  match r.opcode with
  | 0x51 | 0x52 | 0x53 | 0x5e | 0x20 => true
  | 0xf3 | 0xfd => r.cost != 0
  | _ => false

/-- Preserve the original presentation of a closed result. A new price
    list must be replayed from an empty stack and zero paid words. -/
def upgrade? (e : Evidence) (rows : List Row) : Option Evidence := do
  guard (rows.any touches && rows.length ≤ 4096)
  match shape : e.document.body with
  | .meter old body =>
    let ⟨fees,record⟩ ← recover e.source {} rows
    guard (fees != old)
    let last ← final? body
    if eq : old = rows.map (fun r => Fee.fixed r.cost) then
      return ⟨e.source,{e.document with body := .meter fees body},Run.fromEntry e.proof (by
        intro s live _ start
        rw [shape,eq]
        have run := preserve record.sameCost last.down (d := e.document) live
        have entry : change s ({} : Local).words = s := by
          unfold change
          change {s with activeWords := 0} = s
          rw [← start]
        rw [entry] at run
        exact run)⟩
    else none
  | _ => none

end Decompiler.High.ClosedCharges
