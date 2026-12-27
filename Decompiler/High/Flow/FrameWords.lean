import Decompiler.High.Flow.PackedRead
import Decompiler.High.Flow.PackedEffects
import Decompiler.High.Flow.Branch

/-!
Preserve a finite set of known words through a region. Each fact refers
to the current, materialized buffer. Existing suffix rules can consume
these facts as read observations on an otherwise arbitrary image. There
are no pending writes at a jump or at a shared region boundary.
-/
namespace Decompiler.High.Flow.FrameWords
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Image Holds Suffix)
open Dispatcher (Valid)

def image : Cells → Image
  | [] => .initial
  | (p,v)::tail => .read (image tail) (.literal p) (.literal v)

theorem reads {src base env cells mem} :
    Holds src base env (image cells) mem ↔ mem = base ∧ HoldsCells cells mem := by
  induction cells with
  | nil =>
    constructor
    · intro h
      cases h; exact ⟨rfl,emptyCells _⟩
    · rintro ⟨rfl,_⟩; exact .initial
  | cons pair tail ih =>
    obtain ⟨p,v⟩ := pair
    rw [image]
    constructor
    · intro h
      cases h with
      | read before pos val =>
        obtain ⟨same,ok⟩ := ih.mp before
        refine ⟨same,?_⟩
        intro q w hit
        rcases List.mem_cons.mp hit with eq|mem
        · cases eq; cases pos
          exact (Option.some.inj val).symm
        · exact ok q w mem
    · rintro ⟨same,ok⟩
      have known := ok p v (List.mem_cons_self ..)
      exact .read (ih.mpr ⟨same,fun q w h => ok q w (List.mem_cons_of_mem _ h)⟩)
        rfl (congrArg some known.symm)

theorem fresh (cells : Cells) (n : Nat) : Fresh n (image cells).live := by
  induction cells with
  | nil => simp [Fresh,image,Image.live]
  | cons a tail ih =>
    obtain ⟨p,v⟩ := a
    simpa [Fresh,image,Image.live,Arg.binding] using ih

abbrev Code (src : ByteArray) (pc : UInt256) (args : List Arg) (port : Option Port) (cells : Cells) :=
  Suffix src pc args (image cells) (.resume port)

def asCode {src pc args port cells} (r : Framed src pc args port cells) :
    Code src pc args port cells where
  body := r.body
  closes := by
    intro q d s env ks vs mem live vals h sc inside
    obtain ⟨rfl,valid⟩ := inside
    obtain ⟨rfl,known⟩ := reads.mp h
    exact r.closes d s env ks vs live vals known sc valid

def framed {src pc args port cells} (t : Code src pc args port cells) :
    Framed src pc args port cells where
  body := t.body
  closes := fun d s env ks vs live vals facts sc inside =>
    t.closes d s env ks vs s.memory live vals (reads.mpr ⟨rfl,facts⟩) sc ⟨rfl,inside⟩

private def untouched (pos : UInt256) (cells : Cells) :=
  cells.filter fun (p,_) => p.toNat+32 ≤ pos.toNat || pos.toNat+32 ≤ p.toNat

/-- Unknown destinations invalidate all facts. An unknown value at a
    known address kills all overlapping words, even at byte offset 31. -/
def update (keep : Bool) (cells : Cells) (p val : Arg) : Cells :=
  match p with
  | .literal pos =>
    let tail := untouched pos cells
    match val with
    | .literal v => if keep then (pos,v)::tail else tail
    | _ => tail
  | _ => []

private theorem survives {cells m} (known : HoldsCells cells m) (p x : UInt256) :
    HoldsCells (untouched p cells) (MachineState.writeBytes m (IR.be32 x) p.toNat) := by
  intro q v mem
  obtain ⟨hit,apart⟩ := List.mem_filter.mp mem
  simp only [Bool.or_eq_true,decide_eq_true_eq] at apart
  rw [MachineState.readWord,Proof.Memory.outside_slice _ _ _ _ _
    (by rw [Proof.Memory.be32_size]; omega)]
  exact known q v hit

theorem update_holds {env p val off x cells m} (keep : Bool)
    (pos : Arg.word env p = some off) (word : Arg.word env val = some x) (known : HoldsCells cells m) :
    HoldsCells (update keep cells p val) (MachineState.writeBytes m (IR.be32 x) off.toNat) := by
  cases p <;> try exact emptyCells _
  cases pos
  cases val <;> try exact survives known _ _
  cases word
  cases keep
  · exact survives known _ _
  intro q v hit
  rcases List.mem_cons.mp hit with eq|mem
  · cases eq
    rw [MachineState.readWord,Proof.Memory.inside_slice _ _ _ _ _ (Nat.le_refl _)
      (by simp),Nat.sub_self,Bytes.wholeWord,Proof.Memory.decode_be32]
  · exact survives known _ _ q v mem

def store {src pc port cells} (keep : Bool) (p v : Arg) (rest : List Arg)
    (site : Valid src pc .MSTORE none) (cap : rest.length+2 ≤ 1024+2)
    (tail : Code src (pc+1) rest port (update keep cells p v)) :
    Code src pc (p::v::rest) port cells :=
  asCode (Bytes.storeFramed false p v rest site cap (update_holds keep) (framed tail))

/-- Treat a loaded word as a literal only in the continuation whose
    current memory establishes that exact equality. The body still has
    the real MLOAD, expansion charge, and a fresh binding at the read. -/
def loaded (cells : Cells) (p : Arg) (n : Nat) : Arg :=
  match p with
  | .literal q => match cells.lookup q with
    | some v => .literal v
    | none => .local n
  | _ => .local n

private theorem lookup_mem {q v : UInt256} {cells : Cells} (ok : cells.lookup q = some v) :
    (q,v) ∈ cells := by
  induction cells with
  | nil => contradiction
  | cons a cells ih =>
    obtain ⟨x,y⟩ := a
    simp only [List.lookup] at ok
    split at ok
    · rename_i same
      cases eq_of_beq same
      cases ok
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih ok)

private theorem load_word {src env mem cells p n orig off}
    (h : Holds src orig env (.read (image cells) p (.local n)) mem)
    (pos : p.word env = some off) :
    (loaded cells p n).word env = some (MachineState.readWord mem off.toNat) := by
  cases h with
  | read before pe val =>
    cases pe.symm.trans pos
    cases p <;> try exact val
    cases pos
    simp only [loaded]
    split
    · rename_i v found
      have eq := (reads.mp before).2 off v (lookup_mem found)
      exact congrArg some eq.symm
    · exact val

def load {src pc port cells} (p : Arg) (rest : List Arg) (site : Valid src pc .MLOAD none)
    (cap : (p::rest).length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity)
    (n : Nat) (free : Fresh n (p::rest)) (safe : floor port ≤ n)
    (tail : Code src (pc+1) (loaded cells p n::rest) port cells) :
    Code src pc (p::rest) port cells :=
  Immutable.loadIn p rest site cap n free (fresh cells n) safe {
    body := tail.body
    closes := by
      intro q d s env ks vs mem r vals h sc inside
      have full := h
      cases h with
      | read before pos val =>
        refine tail.closes d s env ks vs mem r ?_ before sc inside
        rw [arguments_cons,val] at vals
        rw [arguments_cons,load_word full pos]
        exact vals }

def hash {src pc port cells} (p n : UInt256) (rest : List Arg) (site : Valid src pc .KECCAK256 none)
    (cap : (Arg.literal p::.literal n::rest).length+Operation.KECCAK256.pushArity ≤
      1024+Operation.KECCAK256.popArity)
    (id : Nat) (free : Fresh id rest) (safe : floor port ≤ id)
    (tail : Code src (pc+1) (.local id::rest) port cells) :
    Code src pc (.literal p::.literal n::rest) port cells :=
  Immutable.hashWith p n rest site cap id free (fresh cells id) safe {
    expr := Bytes.unpackWord (.apply "evm.keccak256" [] [Bytes.slice .buffer (.literal p) (.literal n)])
    eval := by
      intro d s env mem live h
      obtain ⟨rfl,_⟩ := reads.mp h
      exact Bytes.digest_eval live (Bytes.slice_eval live (Bytes.buffer live)
        (show Arg.word env (.literal p) = some p from rfl) (show Arg.word env (.literal n) = some n from rfl)) } tail

set_option maxRecDepth 2048 in
/-- LOG can observe and expand memory. Emitting the native operation
    preserves its exact event and gas, and the buffer bytes are unchanged
    on both success and failure. -/
theorem log_memory (op : Operation.LogOp) (s : State) :
    (runOp (.Log op) s none).memory = s.memory := by
  simp only [runOp,callOperation,stepF.log,chargeMem]
  repeat' first | (split <;> try rfl) | rfl
  rename_i expanded _ _ _ _ _
  split at expanded <;> cases expanded <;> rfl

def log {src pc port cells} (e : Effect) (op : Operation.LogOp) (eq : e.op = .Log op)
    (site : Valid src pc e.op none) (args rest : List Arg) (arity : args.length = e.op.popArity)
    (cap : (args++rest).length+e.op.pushArity ≤ 1024+e.op.popArity)
    (n : Nat) (free : Fresh n rest) (safe : floor port ≤ n)
    (tail : Code src (pc+1) (e.shape.slots n rest) port cells) :
    Code src pc (args++rest) port cells :=
  asCode (applyFramed e.rule site args rest arity cap n free safe (by
    intro s vs facts
    change HoldsCells cells (runOp e.op (raw s pc vs) none).memory
    rw [eq,log_memory]
    exact facts) (framed tail))

end Decompiler.High.Flow.FrameWords
