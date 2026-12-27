import Decompiler.High.Outline.Payload
import Decompiler.High.Outline.Packing
import Decompiler.High.Outline.Forwarded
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

open private EvmLang.High.Inline.first EvmLang.High.Inline.weight from EvmLang.Inline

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
  span : Nat := 1
  /-- The fixed codec could already join this binding to its consumer. -/
  mayInline : Bool := false
  /-- Present only for an error frame in the failing arm of a guard. -/
  guardMessageBytes : Option Nat := none

abbrev Log := Array (Option Site)
private abbrev Symbols := Std.HashMap Nat Nat

private def seen (env : Symbols) (index : Nat) (log : Log) (n : Nat) : Log :=
  match env[n]? with
  | some id => log.modify id fun item => item.map fun s => {s with last := index}
  | none => log

private def prices (env : Symbols) (fs : List Fee) (log : Log) :=
  (fs.foldl feeReads []).foldl (seen env log.size) log

def unmeter : Expr → List Fee × Expr
  | .meter fs e => (fs,e)
  | e => ([],e)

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
    mayInline := name.any fun n =>
      EvmLang.High.Inline.first n next && EvmLang.High.Inline.weight value ≤ 9
    ending := if more || name.isNone then none else terminal? next}

private structure Choice where
  code : UInt64 := 1301
  weight : Nat := 0
  locals : Nat := 0
  inputs : List (Nat × Nat) := []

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

private def arm (bound : List Nat) (prior : Choice) (e : Expr) : Nat → Option Choice
  | 0 => none
  | depth+1 => do
    guard (prior.locals ≤ 12)
    let (fees,out) := unmeter e
    let frame : Shape := ⟨fees.foldl feeHash (hash fees.length),
      fees.foldl feeReads [],1 + min 10 fees.length⟩
    match out with
    | .bind false ns value body =>
      let key := mixHash (mixHash frame.code 857) (hash (ns.map Option.isSome))
      let seed ← captureNames bound prior {frame with code := key}
      let next ← arm bound seed value depth
      arm (ns.filterMap id ++ bound) {next with locals := next.locals+1} body depth
    | .branch c a b =>
      let key ← shape {frame with code := mixHash frame.code 859} c
      let seed ← captureNames bound prior key
      let left ← arm bound seed a depth
      arm bound left b depth
    | .tuple es =>
      let result ← shapes {frame with code := mixHash frame.code (hash es.length)} es
      captureNames bound prior result
    | value =>
      let result ← shape {frame with code := mixHash frame.code 313} value
      captureNames bound prior result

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
    selection := true,span := last.locals+1}

private def response? (ns : List (Option Nat)) (rhs body : Expr) : Option Site := do
  let [some n] := ns | none
  let p ← Forwarded.parse? n rhs body
  guard (Forwarded.source p == .bind false ns rhs body)
  return {
    line := ⟨some n,p.front,rhs⟩,term := 0,full := 0,operands := [],
    charges := p.front.foldl feeReads [],weight := 8,next := false,forwarded := some p.costs}

private def insert (env : Symbols) (s : Site) (log : Log) : Log :=
  let mark := seen env log.size
  (s.operands.foldl mark (s.charges.foldl mark log)).push (some s)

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

/-- A discarded branch with one empty arm may turn into a short-circuit
    expression when its other arm becomes a payload call. That frame is
    the last run of bindings in the statement, in either orientation. -/
private def markGuard (log : Log) : Expr → Log
  | .meter _ e => markGuard log e
  | .branch _ (.literal .unit) fail | .branch _ fail (.literal .unit) =>
    match ErrorSyntax.recognize fail with
    | none => log
    | some frame =>
      let count := (ErrorSyntax.roles frame.val.copied).length
      log.modify (log.size-count) fun entry => entry.map fun s =>
        {s with guardMessageBytes := some frame.val.message.length}
  | _ => log

mutual
private def visit (env : Symbols) (log : Log) : Expr → Log
  | .literal _ | .buffer | .nextIter => log
  | .var n => seen env log.size log n
  | .meter fs e => visit env (prices env fs log) e
  | .assign n e => visit env (seen env log.size log n) e
  | .setBuffer e | .exitLoop e | .loop _ e => visit env log e
  | .bind w ns rhs body =>
    let step := match w,ns with
      | false,[some name] => site (some name) rhs body
      | _,_ => none
    match step with
    | some s =>
      let frame := match s.line.value with
        | .apply "unpack_bytes" .. => ErrorSyntax.recognize (.bind w ns rhs body)
        | _ => none
      match frame with
      | some f =>
        let n := (ErrorSyntax.roles f.val.copied).length
        match frameSites log f.val (.bind w ns rhs body) n with
        | some out => out
        | none => log ++ Array.replicate n (none : Option Site)
      | none => visit (env.insert (s.line.name.getD 0) log.size) (insert env s log) body
    | none =>
      let env' := ns.foldl (fun (m : Symbols) (n : Option Nat) => n.elim m m.erase) env
      match if w then none else selection? rhs with
      | some s =>
        let group := insert env s log
        -- An unprofitable outer decision must not hide opportunities
        -- in an individual arm. The outer candidate reserves this
        -- interval only if it is actually chosen.
        let group := if s.span == 1 then group else visit env group rhs
        visit env' group body
      | none =>
        match if w then none else response? ns rhs body with
        | some point => insert env point log
        | none => visit env' (visit env (log.push none) rhs) body
  | .seq e tail =>
    match site none e tail with
    | some s => visit env (insert env s log) tail
    | none => visit env (markGuard (visit env (log.push none) e) e) tail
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
