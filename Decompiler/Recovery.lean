import Decompiler.DSL
import Decompiler.Graph

namespace Decompiler

/-- PCs that can be entered by a literal jump. An unresolved transfer can enter
    any JUMPDEST, so it prevents hiding an independently addressable then-arm. -/
private structure Entries where
  openTargets : Bool := false
  counts : Std.HashMap Nat Nat := {}
  hints : Graph.Hints := {}

private def entries (ops : List Instr) : Entries := Id.run do
  let mut e : Entries := {}
  let mut prev : Instr := op 0xfe
  for i in ops do
    if i.opcode == 0x56 || i.opcode == 0x57 then
      if prev.pushSize?.isSome || prev == op 0x5f then
        let dst := readBE prev.immediate
        e := { e with counts := e.counts.insert dst (e.counts.getD dst 0 + 1) }
      else
        e := { e with openTargets := true }
    prev := i
  return {e with hints := Graph.discover ops}

private def failure? : List Instr → Option FailureData
  | ⟨0x5f, []⟩ :: ⟨0x5f, []⟩ :: ⟨0xfd, []⟩ :: _ => some .emptyPushes
  | ⟨0x5f, []⟩ :: ⟨0x80, []⟩ :: ⟨0xfd, []⟩ :: _ => some .emptyDup
  | ⟨0x60, [0]⟩ :: ⟨0x80, []⟩ :: ⟨0xfd, []⟩ :: _ => some .emptyLegacyDup
  | ⟨0x60, [b]⟩ :: ⟨0x5f, []⟩ :: ⟨0x53, []⟩ :: ⟨0x60, [1]⟩ ::
    ⟨0x5f, []⟩ :: ⟨0xfd, []⟩ :: _ => some (.byte b)
  | _ => none

private def guard? (test : Predicate) : List Instr → Option Form
  | push :: ⟨0x57, []⟩ :: tail => do
    return .require_ test (← push.pushSize?) (← failure? tail)
  | _ => none

/-- The last push before the unconditional jump is the branch address, not a
    statement in the body. Stop at the first control or label. -/
private def untilJump (ops : List Instr) (acc : List Instr := []) :
    Option (List Instr × Nat × List Instr) :=
  match ops with
  | dest :: ⟨0x56, []⟩ :: tail => do return (acc.reverse, ← dest.pushSize?, tail)
  | i :: tail => if SSA.straight i then untilJump tail (i :: acc) else none
  | [] => none

private def ifElse? (e : Entries) (ops : List Instr) : Option Form := do
  let dest :: ⟨0x57, []⟩ :: tail := ops | none
  let tw ← dest.pushSize?
  guard (!e.openTargets && e.counts.getD (readBE dest.immediate) 0 == 1)
  let (no, ew, ⟨0x5b, []⟩ :: yesStart) ← untilJump tail | none
  let yes := yesStart.takeWhile SSA.straight
  return .ifElse tw ew yes no

private def loop? (ops : List Instr) : Option Form := do
  let ⟨0x5b, []⟩ :: t :: ⟨0x15, []⟩ :: ex :: ⟨0x57, []⟩ :: tail := ops | none
  let test ← match t with
    | ⟨0x80, []⟩ => some LoopTest.top
    | ⟨0x34, []⟩ => some LoopTest.callvalue
    | ⟨0x36, []⟩ => some LoopTest.calldataSize
    | _ => none
  let (body, bw, _) ← untilJump tail
  return .forWhile test (← ex.pushSize?) bw body

private def candidate (e : Entries) (ops : List Instr) : Option Form :=
  match ops with
  | ⟨0x15, []⟩ :: tail => guard? .zero tail
  | ⟨0x5b, []⟩ :: _ => loop? ops
  | _ => guard? .nonzero ops <|> ifElse? e ops

/-- A matcher only owns an instruction prefix. It cannot claim a dropped
    instruction or a jump into PUSH data as part of a high-level construct. -/
private def strip (pattern input : List Instr) :
    Option { rest : List Instr // pattern ++ rest = input } :=
  match pattern, input with
  | [], xs => some ⟨xs, rfl⟩
  | p :: ps, x :: xs => do
    if h : p = x then
      let ⟨rest, hr⟩ ← strip ps xs
      return ⟨rest, by simp [h, hr]⟩
    else none
  | _ :: _, [] => none

private structure Match (pc : Nat) (input : List Instr) where
  stmt : Form
  ops : List Instr
  rest : List Instr
  lower_ok : stmt.lower pc = some ops
  consumes : ops ++ rest = input
  progress : rest.length < input.length

private def recognize (e : Entries) (pc : Nat) (input : List Instr) : Option (Match pc input) := do
  let stmt ← candidate e input
  match h : stmt.lower pc with
  | none => none
  | some ops =>
    let ⟨rest, hrest⟩ ← strip ops input
    if nonempty : ops ≠ [] then
      return ⟨stmt, ops, rest, h, hrest, by
        rw [← hrest, List.length_append]
        have := List.length_pos_iff.mpr nonempty
        omega⟩
    else none

private def primitive (e : Entries) (pc : Nat) (i : Instr) : Form :=
  if i = op 0x00 then .stop
  else if i = op 0xf3 then .return_
  else if i = op 0xfd then .revert_
  else if i = op 0x56 then .transfer false (e.hints.getD pc [])
  else if i = op 0x57 then .transfer true (e.hints.getD pc [])
  else .evm i

private theorem primitive_lower (e : Entries) (pc : Nat) (i : Instr) :
    (primitive e pc i).lower pc = some [i] := by
  by_cases hs : i = op 0x00
  · subst i; rfl
  by_cases hr : i = op 0xf3
  · subst i; rfl
  by_cases hv : i = op 0xfd
  · subst i; rfl
  by_cases hj : i = op 0x56
  · subst i; rfl
  by_cases hc : i = op 0x57
  · subst i; rfl
  simp [primitive, hs, hr, hv, hj, hc, Form.lower]

private def recover (e : Entries) (pc : Nat) (s : SSA.Stack) (input : List Instr) :
    { p : Program // lowerFrom pc s p = some input } :=
  match input with
  | [] => ⟨[], rfl⟩
  | i :: tail =>
    match recognize e pc (i :: tail) with
    | some m =>
      let f := SSA.fragment pc s m.ops
      let next := recover e f.nextPC f.stack m.rest
      ⟨⟨m.stmt, f.lines⟩ :: next.val, by
        simp [lowerFrom, m.lower_ok, f, next.property, m.consumes, guard]⟩
    | none =>
      let f := SSA.fragment pc s [i]
      let next := recover e f.nextPC f.stack tail
      ⟨⟨primitive e pc i, f.lines⟩ :: next.val, by
        simp [lowerFrom, primitive_lower, f, next.property, guard]⟩
termination_by input.length
decreasing_by
  · exact m.progress
  · simp

def recoverProgram (runtime : ByteArray) : Program :=
  let ops := decode runtime.data.toList
  (recover (entries ops) 0 ⟨0, 0, []⟩ ops).val

theorem assemble_recoverProgram (runtime : ByteArray) :
    assemble (recoverProgram runtime) = some runtime := by
  simp [assemble, recoverProgram, (recover _ _ _ _).property, decode_encode, guard]

end Decompiler
