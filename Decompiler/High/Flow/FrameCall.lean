import Decompiler.High.Flow.Message
import Decompiler.High.Flow.FrameWords

namespace Decompiler.High.Flow.FrameCall
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

/-- The two trailing stack operands are the requested output start and
    length, including on a call that ultimately returns fewer bytes. -/
def output? (args : List Arg) : Option (Nat × Nat) :=
  match args.reverse with
  | .literal size::.literal off::_ => some (off.toNat,size.toNat)
  | _ => none

private theorem actual {args env xs window} (hint : output? args = some window)
    (read : arguments env args = some xs) : Message.output xs = window := by
  unfold output? at hint
  split at hint
  · rename_i size off rest got
    have same := congrArg List.reverse got
    simp only [List.reverse_reverse,List.reverse_cons] at same
    rw [same,arguments_append,arguments_append] at read
    have one (v : UInt256) : arguments env [.literal v] = some [v] := rfl
    cases prior : arguments env rest.reverse <;> simp [prior,one] at read
    subst xs
    cases hint
    simp [Message.output]
  · contradiction

def retain (cells : Cells) (window : Nat × Nat) : Cells :=
  cells.filter fun (p,_) =>
    p.toNat+32 ≤ window.1 || window.1+window.2 ≤ p.toNat || window.2 == 0

private theorem outside (cells : Cells) (window : Nat × Nat) :
    Outside (retain cells window) window := by
  intro p v hit
  simpa only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,or_assoc] using (List.mem_filter.mp hit).2

/-- Both verified flag outcomes enter the real continuation. A failed
    request and a reverting child need not produce the same bytes. -/
private def reply {src pc rest port cells} (n : Nat) (free : Fresh n rest) (safe : floor port ≤ n)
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

def invoke {src pc port cells window} (k : Message) (site : Valid src pc k.op none)
    (args rest : List Arg) (arity : args.length = k.op.popArity)
    (cap : (args++rest).length+k.op.pushArity ≤ 1024+k.op.popArity)
    (hint : output? args = some window) (n : Nat) (free : Fresh n rest) (safe : floor port ≤ n)
    (yes : Framed src (pc+1) (.literal 1::rest) port (retain cells window))
    (no : Framed src (pc+1) (.literal 0::rest) port (retain cells window)) :
    Framed src pc (args++rest) port cells :=
  let code := messageFramed k site args rest arity cap (by
    intro env xs read
    rw [actual hint read]
    exact outside cells window) (reply n free safe yes no)
  ⟨code.body,fun d s env ks vs live vals facts =>
    code.closes d s env ks vs live vals (fun p v hit => facts p v (List.mem_filter.mp hit).1)⟩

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
