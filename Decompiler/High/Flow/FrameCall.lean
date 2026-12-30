import Decompiler.High.Flow.Message
import Decompiler.High.Flow.FrameWords
import Decompiler.High.Flow.Transfers

namespace Decompiler.High.Flow.FrameCall
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

/-- A whole word must be outside the write window. For unknown lengths
    only a word ending at or before the destination is protected. A known
    empty window needs no information about its destination. -/
private def apart (q : UInt256) (dst len : Arg) : Bool :=
  match dst,len with
  | .literal d,.literal n => q.toNat+32 ≤ d.toNat || d.toNat+n.toNat ≤ q.toNat || n.toNat == 0
  | .literal d,_ => q.toNat+32 ≤ d.toNat
  | _,.literal n => n.toNat == 0
  | _,_ => false

def afterWrite (cells : Cells) (dst len : Arg) : Cells :=
  cells.filter fun (q,_) => apart q dst len

private theorem outside {env dst len d n} (cells : Cells)
    (pos : Arg.word env dst = some d) (count : Arg.word env len = some n) :
    Outside (afterWrite cells dst len) (d.toNat,n.toNat) := by
  intro q v hit
  have valid : apart q dst len = true := (List.mem_filter.mp hit).2
  unfold apart at valid
  split at valid
  · cases pos; cases count
    simpa only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,or_assoc] using valid
  · cases pos
    exact .inl (of_decide_eq_true valid)
  · cases count
    exact .inr (.inr (eq_of_beq valid))
  · contradiction

theorem afterWrite_holds {cells mem env dst len d n}
    (known : HoldsCells cells mem) (pos : Arg.word env dst = some d)
    (count : Arg.word env len = some n) (data : ByteArray) (start : Nat) :
    HoldsCells (afterWrite cells dst len)
      (MachineState.writeBytes mem (MachineState.readPadded data start n.toNat) d.toNat) := by
  intro q v hit
  have gap := outside cells pos count q v hit
  dsimp only at gap
  rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _
    (by rw [Proof.Memory.read_size]; omega)]
  exact known q v (List.mem_filter.mp hit).1

/-- The two trailing call arguments give the requested output start
    and length. A shorter actual reply can only write fewer bytes. -/
def callCells (cells : Cells) (args : List Arg) : Cells :=
  match args.reverse with
  | len::dst::_ => afterWrite cells dst len
  | _ => []

private theorem callOutside {args env xs} (cells : Cells)
    (read : arguments env args = some xs) : Outside (callCells cells args) (Message.output xs) := by
  unfold callCells
  split
  · rename_i len dst rest got
    have same := congrArg List.reverse got
    simp only [List.reverse_reverse,List.reverse_cons] at same
    rw [same,arguments_append,arguments_append] at read
    have empty : arguments env [] = some [] := rfl
    cases prior : arguments env rest.reverse <;> simp [prior,arguments_cons,empty] at read
    cases pos : dst.word env <;> simp [pos] at read
    cases count : len.word env <;> simp [count] at read
    subst xs
    simpa [Message.output] using outside cells pos count
  · intro _ _ hit; contradiction

/-- EXTCODECOPY has a leading account, the other transfers begin at
    their destination. Both walks pass the very same window to afterWrite. -/
def copyCells (cells : Cells) (op : Operation) (args : List Arg) : Cells :=
  match args.drop (op.popArity-3) with
  | dst::_::len::_ => afterWrite cells dst len
  | _ => []

/-- Both verified flag outcomes enter the real continuation. A failed
    request and a reverting child need not produce the same bytes. -/
def reply {src pc rest port cells} (n : Nat) (free : Fresh n rest) (safe : floor port ≤ n)
    (yes : Framed src pc (.literal 1::rest) port cells)
    (no : Framed src pc (.literal 0::rest) port cells) : FrameReply src pc rest port cells where
  id := some n
  body := .branch (.var n) yes.body no.body
  resume := by
    intro d s env ks remaining r read facts v valid sc inside
    let flag := v.toNat != 0
    let vars := (n,Scalar.boolean flag)::env
    let stack := Kont.pop 1::ks
    let choose := Kont.choose yes.body no.body::stack
    let branch := Expr.branch (.var n) yes.body no.body
    have bind : d.step (machine s env (replyKont (some n) branch::ks) (.values (resultValues s v))) =
        some (machine s vars stack (.eval branch),[]) := liveStep r rfl
    have enter : d.step (machine s vars stack (.eval branch)) =
        some (machine s vars choose (.eval (.var n)),[]) := liveStep r rfl
    have lookup : d.step (machine s vars choose (.eval (.var n))) =
        some (machine s vars choose (.values [.boolean flag]),[]) := by
      apply liveStep r
      change (do let x ← List.lookup n vars; some (machine s vars choose (.values [x]),[])) = _
      simp [vars,List.lookup]
    have pick : d.step (machine s vars choose (.values [.boolean flag])) =
        some (machine s vars stack (.eval (if flag then yes.body else no.body)),[]) := liveStep r rfl
    have stable : arguments vars rest = some remaining := (arguments_extend free).trans read
    have scope : sc.valid vars stack := sc.push (.boolean flag) inside safe
    have live := (r.raw pc (v::remaining)).live
    refine Open.before live bind (Open.before live enter (Open.before live lookup (Open.before live pick ?_)))
    rcases valid with rfl|rfl
    · exact no.closes d _ _ _ _ r (by rw [arguments_cons,stable]; rfl) facts sc scope
    · exact yes.closes d _ _ _ _ r (by rw [arguments_cons,stable]; rfl) facts sc scope

def invoke {src pc port cells} (k : Message) (site : Valid src pc k.op none)
    (args rest : List Arg) (arity : args.length = k.op.popArity)
    (cap : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity)
    (resume : FrameReply src (pc+1) rest port (callCells cells args)) :
    Framed src pc (args++rest) port cells :=
  let code := messageFramed k site args rest arity cap (callOutside cells) resume
  ⟨code.body,fun d s env ks vs live vals facts =>
    code.closes d s env ks vs live vals (by
      intro p v hit
      unfold callCells at hit
      split at hit
      · exact facts p v (List.mem_filter.mp hit).1
      · contradiction)⟩

/-- A byte store retains words strictly before or after its one byte. -/
def narrow (cells : Cells) : Arg → Cells
  | .literal q => cells.filter fun (p,_) => p.toNat+32 ≤ q.toNat || q.toNat < p.toNat
  | _ => []

def byte {src pc port cells} (p v : Arg) (rest : List Arg)
    (site : Valid src pc .MSTORE8 none) (cap : rest.length+2 ≤ 1024+2)
    (tail : FrameWords.Code src (pc+1) rest port (narrow cells p)) :
    FrameWords.Code src pc (p::v::rest) port cells :=
  FrameWords.asCode (Bytes.storeFramed true p v rest site cap (by
    intro env off x m pos _ known
    cases p <;> try exact emptyCells _
    cases pos
    intro q value hit
    obtain ⟨mem,apart⟩ := List.mem_filter.mp hit
    simp only [Bool.or_eq_true,decide_eq_true_eq] at apart
    rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _ (by
      change q.toNat + 32 ≤ off.toNat ∨ off.toNat + 1 ≤ q.toNat ∨ 1 = 0 ∨ 32 = (0:Nat)
      omega)]
    exact known q value mem) (FrameWords.framed tail))

theorem query_memory (s : State) {op : Operation}
    (ok : op = .BALANCE ∨ op = .GAS ∨ op = .EXTCODESIZE) :
    (runOp op s none).memory = s.memory := by
  rcases ok with rfl|rfl|rfl <;> simp only [runOp,callOperation,stepF.env,stepF.stackMemFlow] <;>
    repeat' first | (split <;> try rfl) | rfl

end Decompiler.High.Flow.FrameCall

namespace Decompiler.High.Flow.Transfers
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)
open private Origin Origin.op Origin.args Origin.data Origin.write Origin.payment Origin.fee
  Origin.body checkpoint source payment_result split_arg decode_origin charge_eq ready_write
  write_steps meter_step from Decompiler.High.Flow.Transfers

/-- Use the ordinary metered byte transfer, passing the nonoverlapping
    frame facts to the continuation only on a successful payment and
    write. The failing branch has no continuation. -/
private def liftFramed {src pc port cells} (x : Origin Arg) (dst pos len : Arg) (rest : List Arg)
    (site : Valid src pc (Origin.op x) none)
    (cap : (Origin.args x dst pos len rest).length + (Origin.op x).pushArity ≤ 1024 + (Origin.op x).popArity)
    (tail : Framed src (pc+1) rest port (FrameCall.afterWrite cells dst len)) :
    Framed src pc (Origin.args x dst pos len rest) port cells where
  body := .seq (.meter [Origin.fee x dst pos len] (Origin.body x dst pos len)) tail.body
  closes := by
    intro doc s env ks vs r input facts sc inside
    have actual := instruction r site (argLength input ▸ cap)
    obtain ⟨y,ws,h,vals,stack⟩ := decode_origin input
    obtain ⟨d,_,toWord,more,rfl⟩ := split_arg vals
    obtain ⟨p,_,fromWord,last,rfl⟩ := split_arg more
    obtain ⟨n,remaining,count,keep,rfl⟩ := split_arg last
    have args := stack d p n remaining rfl
    subst vs
    have same : (Origin.op x) = (Origin.op y) := by cases h <;> rfl
    rw [same] at actual site
    have low := lowStep r (actual.trans (source r y pc d p n remaining))
    have quiet : ∀ u v, operationEvents (Origin.op y) u v = [] := by cases y <;> intros <;> rfl
    rw [instructionEvents r site,quiet,List.nil_append] at low
    let t := Origin.payment y s d p n
    let k := Kont.next tail.body
    let body := Origin.body x dst pos len
    let operation := Expr.meter [Origin.fee x dst pos len] body
    have enter : doc.step (machine s env ks (.eval (.seq operation tail.body))) =
        some (machine s env (k::ks) (.eval operation),[]) := liveStep r rfl
    have high := meter_step (doc := doc) (ks := k::ks) (e := body) r
      (charge_eq s h toWord fromWord count)
    dsimp only at low
    rcases payment_result r y d p n with ⟨live,within⟩ | ended
    · have running : t.isRunning = true := by simp [t,State.isRunning,live.running]
      let out := Origin.write y t d p n
      have next : Ready src out := ready_write live y d p n
      rw [ite_eq_left running,observeLive (next.raw (pc+1) remaining)] at low
      rw [observeLive live] at high
      have write := write_steps (doc := doc) (ks := k::ks) live h toWord fromWord count within
      have resume : doc.step (machine out env (k::ks) (.values [.unit])) =
          some (machine out env ks (.eval tail.body),[]) := liveStep next rfl
      have unchanged : t.memory = s.memory := by
        unfold t Origin.payment checkpoint pay
        split <;> try rfl
        split <;> rfl
      have saved : HoldsCells (FrameCall.afterWrite cells dst len) out.memory := by
        change HoldsCells _ (MachineState.writeBytes t.memory
          (MachineState.readPadded (Origin.data y t) p.toNat n.toNat) d.toNat)
        rw [unchanged]
        exact FrameCall.afterWrite_holds facts toWord count _ _
      exact Open.join ⟨0,Steps.one low⟩ (scopes enter (scopes high
        (scopes (afterFee live) (write.finish ⟨0,Steps.one resume⟩))))
        (tail.closes doc out env ks remaining next keep saved sc inside)
    · have halted : ¬t.isRunning = true := by
        intro running
        change t.isDone = true at ended
        simp [State.isDone,State.isHalted,running] at ended
      rw [ite_eq_right halted] at low
      exact Open.join ⟨0,Steps.one low⟩ (scopes enter ⟨0,Steps.one high⟩) (Open.done ended ended)

def compileFramed? {src : ByteArray} {pc : UInt256} {slots : List Arg} {port : Option Port}
    (cells : Cells) (op : Operation) (site : Valid src pc op none)
    (cap : slots.length + op.pushArity ≤ 1024 + op.popArity)
    (tail : Framed src (pc+1) (slots.drop op.popArity) port (FrameCall.copyCells cells op slots)) :
    Option (Framed src pc slots port cells) :=
  match op, slots with
  | .CALLDATACOPY, d::p::n::rest => some (liftFramed Origin.calldata d p n rest site cap tail)
  | .CODECOPY, d::p::n::rest => some (liftFramed Origin.code d p n rest site cap tail)
  | .MCOPY, d::p::n::rest => some (liftFramed Origin.buffer d p n rest site cap tail)
  | .RETURNDATACOPY, d::p::n::rest => some (liftFramed Origin.returndata d p n rest site cap tail)
  | .EXTCODECOPY, a::d::p::n::rest => some (liftFramed (Origin.account a) d p n rest site cap tail)
  | _, _ => none

end Decompiler.High.Flow.Transfers
