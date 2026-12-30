import Decompiler.High.ExactMatch
import Batteries.Tactic.OpenPrivate
import Decompiler.High.Outline.Payload
import Decompiler.High.Outline.Packing
import Decompiler.High.Outline.Forwarded
import Decompiler.High.Outline.ReplyParse
import Decompiler.High.Outline.WordEntry
import Decompiler.High.Outline.IndexParse
import Decompiler.High.Outline.ChoiceArm
import EvmLang.ErrorSyntax
import EvmLang.Inline
import Std.Data.HashMap.Basic

/-!
Scan lexical statement positions in preorder, not variable numbers.
Each binding records the last statement reading it, including hidden
operands. The scan proposes repeated regions. It is not evidence that
two expressions are equal or that a result may be dropped.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics

namespace Occurrences

open private EvmLang.High.Inline.first EvmLang.High.Inline.focus
  EvmLang.High.Inline.operand EvmLang.High.Inline.operands
  EvmLang.High.Inline.weight EvmLang.High.Inline.weights from EvmLang.Inline

/-- The common single-result signatures already have a checked fast path.
    Use the codec itself for every other primitive, including native reads. -/
private def headWeight (op : String) (fs : List Field) : Nat :=
  if Simplify.unaryOutput op fs then 1 + fs.length
  else EvmLang.High.Inline.weight (.apply op fs [])

private theorem headWeight_eq (op : String) (fs : List Field) :
    headWeight op fs = EvmLang.High.Inline.weight (.apply op fs []) := by
  unfold headWeight
  split
  · rename_i single
    rw [Simplify.unaryOutput_eq] at single
    cases h : pureTypes op fs <;>
      simp [EvmLang.High.Inline.weight,EvmLang.High.Inline.weights,h] at single ⊢
  · rfl

/- The codec looks for a use, then weighs each missed operand to decide
   whether to proceed. Reweighing a nested application at every ancestor
   can be quadratic. Return none on a hit and the weight capped at the
   codec's barrier on a miss. With no target this just weighs the value.
   Only an individual operand can block a later use. The sum is for the
   enclosing application. -/
mutual
private def probe (target : Option Nat) : Expr → Option Nat
  | .var i => if target.any (i == ·) then none else some 1
  | .meter _ e => probe target e
  | .apply op fs es => (probes target es).map fun w => min 100 (headWeight op fs + w)
  | e => some (EvmLang.High.Inline.weight e)
termination_by structural e => e

private def probes (target : Option Nat) : List Expr → Option Nat
  | [] => some 0
  | e::es => do
    let w ← probe target e
    if w < 100 then (probes target es).map fun ws => min 100 (w + ws)
    else some 100
termination_by structural es => es
end

private def outcome (hit : Bool) (w : Nat) : Option Nat :=
  if hit then none else some (min 100 w)

private theorem outcome_isNone (hit : Bool) (w : Nat) : (outcome hit w).isNone = hit := by
  cases hit <;> rfl

mutual
private theorem probe_eq (target : Option Nat) (e : Expr) :
    probe target e = outcome (target.any (EvmLang.High.Inline.operand · e))
      (EvmLang.High.Inline.weight e) := by
  cases e with
  | meter fs e => rw [probe,probe_eq]; rfl
  | apply op fs es =>
    rw [probe,probes_eq]
    simp only [EvmLang.High.Inline.operand]
    cases target.any (EvmLang.High.Inline.operands · es) with
    | true => rfl
    | false =>
      simp only [outcome,Bool.false_eq_true,ite_false,Option.map_some,Option.some.injEq,
        headWeight_eq,EvmLang.High.Inline.weight,EvmLang.High.Inline.weights]
      split <;> omega
  | literal v =>
    cases v <;> cases target <;>
      simp [probe,outcome,EvmLang.High.Inline.operand,EvmLang.High.Inline.weight] <;> split <;> rfl
  | _ => cases target <;> simp [probe,outcome,EvmLang.High.Inline.operand,EvmLang.High.Inline.weight]
termination_by structural e

private theorem probes_eq (target : Option Nat) (es : List Expr) :
    probes target es = outcome (target.any (EvmLang.High.Inline.operands · es))
      (EvmLang.High.Inline.weights es) := by
  cases es with
  | nil => cases target <;> rfl
  | cons e es =>
    have uses : target.any (EvmLang.High.Inline.operands · (e::es)) =
        (target.any (EvmLang.High.Inline.operand · e) ||
          (EvmLang.High.Inline.weight e < 100 && target.any (EvmLang.High.Inline.operands · es))) := by
      cases target <;> simp [EvmLang.High.Inline.operands]
    rw [probes,probe_eq,probes_eq,uses,EvmLang.High.Inline.weights]
    cases target.any (EvmLang.High.Inline.operand · e) with
    | true => rfl
    | false =>
      by_cases h : EvmLang.High.Inline.weight e < 100
      · cases target.any (EvmLang.High.Inline.operands · es) <;>
          simp [outcome,h,Nat.min_eq_right (Nat.le_of_lt h)] <;> omega
      · simp [outcome,h,Nat.min_eq_left (Nat.le_of_not_gt h)] <;> omega
termination_by structural es
end

private def focus (n : Nat) : Expr → Bool
  | .meter _ e => focus n e
  | .apply _ _ es => (probes (some n) es).isNone
  | .branch e .. | .setBuffer e | e => (probe (some n) e).isNone

private theorem focus_eq (n : Nat) (e : Expr) : focus n e = EvmLang.High.Inline.focus n e := by
  cases e with
  | meter _ e => exact focus_eq n e
  | _ => simp [focus,EvmLang.High.Inline.focus,probe_eq,probes_eq,outcome_isNone,
      EvmLang.High.Inline.operand]
termination_by structural e

private def mayJoin (name : Option Nat) (value next : Expr) : Bool :=
  name.any fun n =>
    let first := match next with
      | .seq e _ | .bind _ _ e _ => focus n e
      | e => focus n e
    first && (probe none value).any (· ≤ 9)

private theorem mayJoin_eq (name : Option Nat) (value next : Expr) :
    mayJoin name value next = name.any fun n =>
      EvmLang.High.Inline.first n next && EvmLang.High.Inline.weight value ≤ 9 := by
  have small : (probe none value).any (· ≤ 9) = decide (EvmLang.High.Inline.weight value ≤ 9) := by
    simp [probe_eq,outcome] <;> omega
  cases next <;> simp only [mayJoin,small,focus_eq,EvmLang.High.Inline.first]

private structure Shape where
  code : UInt64
  reads : List Nat := []
  weight : Nat := 1

/- Reject message primitives, observable reads, and nested statements
   before any substring search. A later translation uses the language's
   actual operation signatures and operand types. -/
private def candidate : String → Bool
  | "+" | "-" | "*" | "/" | "%" | "<<" | ">>" | "&" | "^" | "|" | "==" | "!="
  | "<" | ">" | "<=" | ">=" | "++" | "!" | "evm.iszero" | "bool.word"
  | "evm.not" | "evm.addmod" | "evm.mulmod" | "evm.exp" | "evm.byte" | "evm.clz"
  | "evm.sdiv" | "evm.smod" | "evm.sar" | "evm.slt" | "evm.sgt" | "evm.signextend"
  | "evm.keccak256" | "pack_bytes" | "unpack_bytes" | "pack_bits" | "unpack_bits"
  | "cast" | "abi.packed_store" | "abi.packed_window" | "abi.ceil32" | "abi.dynamic_size"
  | "slot.array" | "slot.mapping" | "storage.bytes_length" | "slice" | "slice_zero_padded"
  | "abi.error_words_window" | "abi.error_copy_window"
  | "overlay" | "with_byte" | "bytes.zeros" => true
  | _ => false

/-- Grouping on the low host word alone loses the distinguishing bytes
    of left-aligned messages and the high bits of masks. Inspect every
    limb before grouping. Exact equality is still checked after lowering. -/
private def wordHash (n : Nat) : UInt64 :=
  if n < 2^64 then mixHash 29 n.toUInt64
  else mixHash (mixHash n.toUInt64 (n >>> 64).toUInt64)
    (mixHash (n >>> 128).toUInt64 (n >>> 192).toUInt64)

private def column (h : UInt64) : Field → UInt64
  | .uint n => mixHash h (mixHash 1 (hash n))
  | .sint n => mixHash h (mixHash 2 (hash n))
  | .fixed n => mixHash h (mixHash 3 (hash n))
  | .address => mixHash h 4
  | .boolean => mixHash h 5
  | .tail => mixHash h 6

mutual
private def shape (s : Shape) : Expr → Option Shape
  | .literal (.boolean b) =>
    some {s with code := mixHash s.code (if b then 1217 else 1223),weight := s.weight+1}
  | .literal (.uint v) => some {s with code := mixHash s.code (wordHash v.toNat), weight := s.weight + (if v.toNat < 65536 then 1 else 6)}
  | .literal (.bytes v) =>
    some {s with code := mixHash s.code (hash v),weight := s.weight + 1 + min 16 (v.length/4)}
  | .buffer => some {s with code := mixHash s.code 19,weight := s.weight+1}
  | .var n => some ⟨mixHash s.code 31,n::s.reads,s.weight+1⟩
  | .apply name fs es =>
    if candidate name then
      -- Keep the cost of the equivalent add, mask and two constants.
      let nodes := if name == "abi.ceil32" || name == "abi.dynamic_size" then 5 else 1
      let code := mixHash s.code (fs.foldl column (mixHash (hash name) (hash fs.length)))
      shapes {s with code, weight := s.weight+nodes+fs.length} es
    else none
  | _ => none
termination_by structural e => e

private def shapes (s : Shape) : List Expr → Option Shape
  | [] => some s
  | e::es => do shapes (← shape s e) es
termination_by structural es => es
end

def feeReads (ns : List Nat) : Fee → List Nat
  | .fixed _ => ns
  | .branch n .. => n::ns
  | .amount a | .exponent _ a => use ns a
  | .memory _ a b _ => use (use ns a) b
  | .ranges _ a b c _ | .returnRange _ a b c _ | .accountRange _ a b c _ =>
    use (use (use ns a) b) c
where
  use (xs : List Nat) : Operand → List Nat
    | .const _ => xs
    | .var i => i::xs

private def chargeArg (s : UInt64) : Operand → UInt64
  | .const n => mixHash s (wordHash n)
  | .var _ => mixHash s 757

private def feeHash (s : UInt64) : Fee → UInt64
  | .fixed n => mixHash s (hash n)
  | .amount v => chargeArg (mixHash s 619) v
  | .exponent base v => chargeArg (mixHash s (mixHash 643 (hash base))) v
  | .memory base a b rate => chargeArg (chargeArg (named 653 base rate) a) b
  | .ranges base a b c rate => chargeArg (chargeArg (chargeArg (named 659 base rate) a) b) c
  | .returnRange base a b c rate => chargeArg (chargeArg (chargeArg (named 661 base rate) a) b) c
  | .accountRange base a b c rate => chargeArg (chargeArg (chargeArg (named 673 base rate) a) b) c
  | .branch _ a b => named 677 a b
where
  named (id : UInt64) (n k : Nat) := mixHash (mixHash s id) (mixHash (hash n) (hash k))

structure Terminal where
  exit : Ending
  code : UInt64
  inputs : List Nat
  weight : Nat

private def terminal? (next : Expr) : Option Terminal := do
  let exit ← Ending.parse? next
  guard (Packing.parse? (.apply exit.name [] [exit.arg])).isNone
  let term ← shape {code := hash exit.name} exit.arg
  let code := exit.fees.foldl feeHash term.code
  return ⟨exit,code,(exit.fees.foldl feeReads []).reverse ++ term.reads.reverse,term.weight⟩

/-- A shared test may move the read which feeds it into the same
    declaration. Neither price list is part of the search key. -/
structure Predicate where
  key : UInt64
  inputs : List Nat
  fees : List Fee
  test : Expr

inductive GuardInfo where
  | message (width : Nat) (triple : Option (Expr × List (Option Nat) × Expr × Expr))
  | predicate (check : Predicate)
  | lastIndex (key : UInt64) (address result middleWidth gate : Nat)

structure Site where
  line : Line
  term : UInt64
  full : UInt64
  operands : List Nat
  charges : List Nat
  weight : Nat
  next : Bool
  ending : Option Terminal := none
  last : Nat := 0
  frame : Option (Nat × UInt64) := none
  packed : Option Octets := none
  forwarded : Option Forwarded.Costs := none
  selection : Bool := false
  /-- A conditional returning a new image and these original tuple slots.
      An empty list means a discarded branch result. -/
  imageChoice : Option (List Nat) := none
  /-- A selection with an empty-data revert on a failure path. -/
  checked : Bool := false
  indexed : Bool := false
  wordLoop : Option WordLoop.Template := none
  /-- All three copy results share one last-use bound. -/
  cursors : Option Nat := none
  replyBuffer : Option ReplyBuffer.Costs := none
  span : Nat := 1
  /-- The fixed codec could already join this binding to its consumer. -/
  mayInline : Bool := false
  /-- Count expression reads independently of the fee-only last use. -/
  visible : Nat := 0
  /-- A guard can share its predicate or its failure payload. -/
  guarded : Option GuardInfo := none

def Site.guardMessageBytes (s : Site) : Option Nat :=
  match s.guarded with
  | some (.message width _) => some width
  | _ => none

abbrev Log := Array (Option Site)
private abbrev Symbols := Std.HashMap Nat Nat

private def seen (operand : Bool) (env : Symbols) (index : Nat) (log : Log) (n : Nat) : Log :=
  match env[n]? with
  | some id => log.modify id fun item => item.map fun s => {s with last := index,visible := if operand then s.visible+1 else s.visible}
  | none => log

private def prices (env : Symbols) (fs : List Fee) (log : Log) :=
  (fs.foldl feeReads []).foldl (seen false env log.size) log

def unmeter : Expr → List Fee × Expr
  | .meter fs e => (fs,e)
  | e => ([],e)

/-- Limit the proposal to a substantial byte decode with a single
    local in its address. The final check independently lowers both
    expressions and looks up the exact declaration at the selected ID. -/
private def predicate? (n : Nat) (rhs next : Expr) (key : UInt64) : Option GuardInfo := do
  let .apply "unpack_bytes" _ [.apply "slice_zero_padded" [] [.buffer,.var addr,.literal (.uint _)]] := rhs | none
  match next with
  | .seq (.meter fs (.branch test _ _)) _ =>
    let .apply _ [] [_,_] := test | none
    let cond ← shape {code := key} test
    guard (cond.reads.contains n)
    let inputs := (addr::cond.reads.reverse.filter (· != n)).eraseDups
    guard (inputs.length ≤ 3)
    return .predicate ⟨cond.code,inputs,fs,test⟩
  | .bind false [some j] (.meter gs (.apply "-" [] [.var i,.literal (.uint k)]))
      (.seq (.meter hs (.branch (.apply "<" [] [.var a,.var b]) _ _)) _) =>
    guard (i == n && k == 1 && j != n && a == j && b == n && !gs.isEmpty && !hs.isEmpty)
    return .lastIndex (mixHash key 41) addr j gs.length hs.length
  | _ => none

private def site (name : Option Nat) (v next : Expr) : Option Site := do
  let (fees,rhs) := unmeter v
  let value ← match name with
    | none => match rhs with | .setBuffer e => some e | _ => none
    | some _ => some rhs
  let term ← shape {code := if name.isSome then 17 else 13} value
  let full := fees.foldl feeHash term.code
  let more := match next with | .bind .. | .seq .. => true | _ => false
  return {
    line := ⟨name,fees,value⟩,term := term.code,full,operands := term.reads.reverse,
    charges := (fees.foldl feeReads []).reverse,weight := term.weight,next := more,
    mayInline := mayJoin name value next
    guarded := match name with
      | some n => predicate? n value next term.code
      | none => none
    ending := if more || name.isNone then none else terminal? next}

private structure Choice where
  code : UInt64 := 1301
  weight : Nat := 0
  /-- Inner bindings and sequences in lexical preorder. -/
  locals : Nat := 0
  inputs : List (Nat × Nat) := []
  checked : Bool := false

/-- Distinguish lexical references in an arm from the incoming
    arguments of the whole selection. Reserve a separate bit for each
    namespace. A right-hand side still sees the previous bindings. -/
private def captureNames (bound : List Nat) (prior : Choice) (s : Shape) : Option Choice := do
  let mut inputs := prior.inputs
  let mut code := mixHash prior.code s.code
  for n in s.reads.reverse do
    if let some index := bound.idxOf? n then
      code := mixHash code (hash (2*index))
    else
      let k := inputs.length
      let id := (inputs.lookup n).getD k
      if id == k then
        guard (k < 6)
        inputs := (n,k)::inputs
      code := mixHash code (hash (2*id+1))
  return {prior with code,inputs,weight := prior.weight+s.weight}

private def armFrame (fees : List Fee) (tag : UInt64) : Shape :=
  let n := fees.length
  ⟨mixHash (fees.foldl feeHash (hash n)) tag,fees.foldl feeReads [],1 + min 10 n⟩

private def arm (bound : List Nat) (prior : Choice) (e : Expr) : Nat → Option Choice
  | 0 => none
  | depth+1 => do
    guard (prior.locals ≤ 12)
    let (fees,out) := unmeter e
    match out with
    | .bind false ns value body =>
      let frame := armFrame fees 857
      let key := mixHash frame.code (hash (ns.map Option.isSome))
      let seed ← captureNames bound prior {frame with code := key}
      let next ← arm bound seed value depth
      arm (ns.filterMap id ++ bound) {next with locals := next.locals+1} body depth
    | .branch c a b =>
      let seed ← test prior fees c
      let left ← arm bound seed a depth
      arm bound left b depth
    | .seq (.meter (f::fs) (.branch c (.literal .unit)
          (.meter (g::gs) (.apply "revert" [] [.literal (.bytes [])])))) tail =>
      -- The sequence occupies one position. Its own fees, the test and
      -- the failure path all see the same bindings as the tail.
      let step ← captureNames bound prior (armFrame fees 863)
      let seed ← test step (f::fs) c
      let next ← failure seed (g::gs)
      arm bound {next with locals := next.locals+1} tail depth
    | .apply "revert" [] [.literal (.bytes [])] => failure prior fees
    | .tuple es =>
      let result ← shapes (armFrame fees (hash es.length)) es
      captureNames bound prior result
    | value =>
      let result ← shape (armFrame fees 313) value
      captureNames bound prior result
where
  test (p : Choice) (fs : List Fee) (c : Expr) : Option Choice := do
    let key ← shape (armFrame fs 859) c
    captureNames bound p key
  failure (p : Choice) (fs : List Fee) : Option Choice :=
    captureNames bound {p with checked := true} (armFrame fs 877)

/-- Index short decisions with their arm-local calculations. Only the
    proposal search is bounded here. Each accepted body is lowered and
    checked at every point where it is called. -/
private def selection? (v : Expr) : Option Site := do
  let (fees,value) := unmeter v
  let .branch c a b := value | none
  let test ← shape {code := 1301} c
  let seed ← captureNames [] {} test
  let first ← arm [] seed a 7
  let last ← arm [] first b 7
  let args := last.inputs.reverse.map Prod.fst
  guard (!args.isEmpty)
  return {
    line := ⟨none,fees,value⟩,term := last.code,full := last.code,operands := args,
    charges := fees.foldl feeReads [],weight := last.weight,next := false,
    selection := true,checked := last.checked,span := last.locals+1}

private def imageArm (tag : UInt64) (prior : Choice) (arm : ImageChoice.Arm) : Option Choice := do
  let mut current := {prior with code := mixHash prior.code tag}
  let mut bound := []
  for line in arm.lines do
    let frame := armFrame line.fees (if line.name.isSome then 1039 else 1049)
    current ← captureNames bound current (← shape frame line.value)
    if let some n := line.name then bound := n::bound
  let values ← shapes (armFrame arm.fees (hash arm.values.length)) arm.values
  captureNames bound current values

/-- Probe a conditional update only after ordinary expressions and
    pure selections have failed. The original recursive traversal
    counts all reads, including fees, exactly once. -/
private def imageChoice? (names : List (Option Nat)) (rhs : Expr) : Option Site := do
  let (fees,value) := unmeter rhs
  let p ← ImageChoice.propose? names.length value
  let outputs := names.filterMap id
  guard (outputs.length == names.length)
  let seed ← captureNames [] {} (← shape {code := 1051} p.test)
  let yes ← imageArm 1061 seed p.yes
  let no ← imageArm 1063 yes p.no
  return {
    line := ⟨none,fees,value⟩,term := no.code,full := no.code,
    operands := no.inputs.reverse.map Prod.fst,charges := fees.foldl feeReads [],
    weight := no.weight,next := false,selection := true,imageChoice := some outputs,span := p.span}

/-- Normalize local references in loop order. Include all guard and
    body prices, leaving just the caller's prefix outside the key.
    A later comparison checks the whole lowered declaration. -/
private def indexed? (e : Expr) : Option Site := do
  let .meter fees raw := e | none
  let .bind true [some _] (.literal (.uint _)) (.loop [.number] _) := raw | none
  guard (!fees.isEmpty)
  let ⟨p,_⟩ ← IndexLoop.parse? raw
  let entry := mixHash (wordHash p.seed.toNat) (if p.onTrue then 887 else 907)
  let mut bound := [p.index]
  let mut seen ← captureNames bound {} (← shape (armFrame p.checks entry) p.test)
  for line in p.lines do
    let frame := armFrame line.fees (if line.name.isSome then 911 else 919)
    seen ← captureNames bound seen (← shape frame line.value)
    if let some n := line.name then bound := n :: bound
  let last ← captureNames bound seen (← shape (armFrame p.prices 929) p.step)
  return {
    line := ⟨none,fees,raw⟩,term := last.code,full := last.code,
    operands := last.inputs.reverse.map Prod.fst,charges := fees.foldl feeReads [],
    weight := last.weight+8,next := false,selection := true,indexed := true,
    span := p.lines.length+4}

/-- The enclosing binding, three inner bindings, and four sequences
    occupy eight positions in the shared preorder. The helper keeps
    their meter structure, with a fourth register for the image. -/
private def sharedLoop? (v : Expr) : Option Site := do
  let (fees,value) := unmeter v
  let p ← WordLoop.parse? value
  guard (p.safe {})
  let a ← shapes {code := 0} p.args
  return {
    line := ⟨none,fees,value⟩,term := 0,full := 0,operands := a.reads.reverse,
    charges := fees.foldl feeReads [],weight := 30,next := false,
    selection := true,wordLoop := some p.template,span := 8}

/-- Five internal bindings and three commits in the nonempty arm,
    plus the two outer bindings. The caller owns the first price list. -/
private def reply? (ns : List (Option Nat)) (first body : Expr) : Option Site := do
  let [some n] := ns | none
  let .meter _ (.apply "evm.returndatasize" [] []) := first | none
  let .bind false names second _ := body | none
  guard (names == ReplyBuffer.oldNames n)
  let p ← ReplyBuffer.parse? n first second
  return {
    line := ⟨none,p.prefixFees,first⟩,term := 0,full := 0,operands := [],
    charges := p.prefixFees.foldl feeReads [],weight := 42,next := false,
    selection := true,replyBuffer := some p.costs,span := 10}

private def response? (ns : List (Option Nat)) (rhs body : Expr) : Option Site := do
  let [some n] := ns | none
  let p ← Forwarded.parse? n rhs body
  guard (Forwarded.source p == .bind false ns rhs body)
  return {
    line := ⟨some n,p.front,rhs⟩,term := 0,full := 0,operands := [],
    charges := p.front.foldl feeReads [],weight := 8,next := false,forwarded := some p.costs}

private def insert (env : Symbols) (s : Site) (log : Log) : Log :=
  let paid := s.charges.foldl (seen false env log.size) log
  (s.operands.foldl (seen true env log.size) paid).push (some s)

/- Preserve the compact error syntax as a single candidate. A complete
   frame has no external name reads other than fees. Keep its byte
   literal in the window expression, where the fixed codec can print
   a readable string. Avoid extracting just a prefix of the template. -/
private def frameSites (log : Log) (f : ErrorSyntax.Frame) (e : Expr) (n : Nat) :
    Option Log := do
  let mut result := log
  let mut rest := e
  let mut key := mixHash (hash f.copied) (hash f.message)
  for i in [:n] do
    let .bind false [some name] rhs body := rest | none
    let s ← site (some name) rhs body
    guard ((i+1 == n) == s.ending.isSome)
    if i != 0 then key := s.line.fees.foldl feeHash (mixHash key (hash i))
    if let some endAt := s.ending then key := endAt.exit.fees.foldl feeHash key
    result := result.push (some {s with next := false})
    rest := body
  return result.modify log.size fun item => item.map fun s =>
    {s with frame := some (n,key)}

/-- Keep the growing log out of speculative pushes. Only after validation
    do we append the marked sites or reserve the same positions on failure. -/
private def appendFrame (log : Log) (f : ErrorSyntax.Frame) (e : Expr) (n : Nat) : Log :=
  let delta := match frameSites #[] f e n with
    | some sites => sites
    | none => Array.replicate n none
  delta.foldl Array.push log

private theorem modify_suffix {α : Type} (xs ys : Array α) (i : Nat) (g : α → α) :
    (xs ++ ys).modify (xs.size+i) g = xs ++ ys.modify i g := by
  apply Array.toList_inj.mp
  simp only [Array.toList_modify,Array.toList_append,← Array.length_toList]
  induction xs.toList with
  | nil => simp
  | cons a l ih =>
    simp [Nat.succ_add,List.modify]
    exact ih

/-- A prefix shifts the sites and their marker together. Discovery can
    fail at any step, independently of that prefix. -/
private theorem frameSites_append (log init : Log) (f : ErrorSyntax.Frame) (e : Expr) (n : Nat) :
    frameSites (log ++ init) f e n = (frameSites init f e n).map (log ++ ·) := by
  simp only [frameSites,Std.Legacy.Range.forIn_eq_forIn_range',Array.size_append]
  generalize List.range' .. = indices
  generalize mixHash (hash f.copied) (hash f.message) = key
  generalize init.size = start
  induction indices generalizing init e key with
  | nil => simp [modify_suffix]
  | cons i is ih =>
    rw [List.forIn_cons,List.forIn_cons]
    dsimp only
    split
    · rename_i name rhs body
      cases site (some name) rhs body with
      | none => rfl
      | some s =>
        simp only [bind,Option.bind]
        cases (guard ((i+1 == n) == s.ending.isSome) : Option Unit) with
        | none => rfl
        | some =>
          rw [← Array.append_push]
          cases (i != 0) <;> cases s.ending <;> exact ih ..
    · rfl

private theorem appendFrame_eq (log : Log) (f : ErrorSyntax.Frame) (e : Expr) (n : Nat) :
    appendFrame log f e n =
      match frameSites log f e n with
      | some out => out
      | none => log ++ Array.replicate n (none : Option Site) := by
  have eq := frameSites_append log #[] f e n
  rw [Array.append_empty] at eq
  unfold appendFrame
  rw [eq]
  cases frameSites #[] f e n <;> rfl

/-- A discarded branch with one empty arm may turn into a short-circuit
    expression when its other arm becomes a payload call. That frame is
    the last run of bindings in the statement, in either orientation. -/
private def markGuard (log : Log) (front tail : Expr) : Expr → Log
  | .meter _ e => markGuard log front tail e
  | .branch _ (.literal .unit) fail | .branch _ fail (.literal .unit) =>
    match ExactMatch.frame fail with
    | none => log
    | some frame =>
      let count := (ErrorSyntax.roles frame.val.copied).length
      log.modify (log.size-count) fun entry => entry.map fun s =>
        let triple := match tail with
          | .bind false [some a,some b,k] rhs (.seq back _) =>
            some (front,[some a,some b,k],rhs,back)
          | _ => none
        {s with guarded := some (.message frame.val.message.length triple)}
  | _ => log

mutual
private def visit (env : Symbols) (log : Log) : Expr → Log
  | .literal _ | .buffer | .nextIter => log
  | .var n => seen true env log.size log n
  | .meter fs e => visit env (prices env fs log) e
  | .assign n e => visit env (seen true env log.size log n) e
  | .setBuffer e | .exitLoop e | .loop _ e => visit env log e
  | .bind w ns rhs body =>
    let step := match w,ns with
      | false,[some name] => site (some name) rhs body
      | _,_ => none
    match step with
    | some s =>
      let frame := match s.line.value with
        | .apply "unpack_bytes" .. => ExactMatch.frame (.bind w ns rhs body)
        | _ => none
      match frame with
      | some f =>
        let n := (ErrorSyntax.roles f.val.copied).length
        appendFrame log f.val (.bind w ns rhs body) n
      | none =>
        let index := log.size
        let sites := insert env s log
        visit (env.insert (s.line.name.getD 0) index) sites body
    | none =>
      match if w then none else (selection? rhs <|> sharedLoop? rhs <|> indexed? rhs) with
      | some s =>
        let s := match ns with
          | [some n] => if s.indexed then {s with line := {s.line with name := some n}} else s
          | [some n,some k,some l] =>
            if s.wordLoop.isSome && k == n+1 && l == n+2 then {s with cursors := some n} else s
          | _ => s
        -- Keep only the index alive across insertion. Holding the
        -- entire old array would force a copy at every decision.
        let index := log.size
        let group := insert env s log
        -- An unprofitable outer decision must not hide opportunities
        -- in an individual arm. The outer candidate reserves this
        -- interval only if it is actually chosen.
        let group := if s.wordLoop.isSome then group ++ Array.replicate (s.span-1) none
          else if s.span == 1 then group else visit env group rhs
        let env' := ns.foldl (fun (m : Symbols) (n : Option Nat) => n.elim m m.erase) env
        let env' := match s.cursors with
          | some n => ((env.insert n index).insert (n+1) index).insert (n+2) index
          | none => env'
        let env' := match s.line.name with
          | some n => if s.indexed then env.insert n index else env'
          | none => env'
        visit env' group body
      | none =>
        match if w then none else response? ns rhs body <|> reply? ns rhs body with
        | some point =>
          let next := insert env point log
          if point.replyBuffer.isSome then
            let env' := ns.foldl (fun (m : Symbols) (n : Option Nat) => n.elim m m.erase) env
            visit env' next body
          else next
        | none =>
          let point := if w then none else imageChoice? ns rhs
          -- Every result must be dead beyond a proposed common suffix.
          -- Include price-only uses in the same last-use bound.
          let env' := match point.bind (·.imageChoice) with
            | some [a] => env.insert a log.size
            | some [a,b] => (env.insert a log.size).insert b log.size
            | _ => ns.foldl (fun (m : Symbols) (n : Option Nat) => n.elim m m.erase) env
          -- Finish reading the old index before transferring the log.
          let seen := visit env (log.push point) rhs
          visit env' seen body
  | .seq e tail =>
    match site none e tail with
    | some s => visit env (insert env s log) tail
    | none => visit env (markGuard (visit env (log.push (imageChoice? [] e)) e) e tail e) tail
  | .branch c a b => visit env (visit env (visit env log c) a) b
  | .andThen a b | .orElse a b | .whileDo a b => visit env (visit env log a) b
  | .forIn i a b | .builder i a b => visit (env.erase i) (visit env log a) b
  | .apply name fs es =>
    match Packing.parse? (.apply name fs es) with
    | none => visitList env log es
    | some p =>
      -- The single closed operand occupies a lexical position of its
      -- own. It cannot be consumed by an earlier prefix or suffix.
      let s : Site := {
        line := ⟨none,[],Packing.term p.bytes (.literal (.uint p.word))⟩
        term := 0, full := 0, operands := [], charges := [], weight := 0,
        next := false, packed := some p.bytes}
      log.push (some s)
  | .invoke _ es | .tuple es => visitList env log es
termination_by structural e => e

private def visitList (env : Symbols) (log : Log) : List Expr → Log
  | [] => log
  | a::as => visitList env (visit env log a) as
termination_by structural es => es
end

def scan (e : Expr) : Log := visit {} #[] e

end Occurrences
end Decompiler.High.Outline
