import Decompiler.High.Outline.Lines
import EvmLang.ErrorSyntax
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
  | "overlay" | "with_byte" | "bytes.zeros" => true
  | _ => false

mutual
private def shape (s : Shape) : Expr → Option Shape
  | .literal (.uint v) => some {s with code := mixHash s.code (hash v.toNat), weight := s.weight + (if v.toNat < 65536 then 1 else 6)}
  | .buffer => some {s with code := mixHash s.code 19,weight := s.weight+1}
  | .var n => some ⟨mixHash s.code 31,n::s.reads,s.weight+1⟩
  | .apply name fs es =>
    if candidate name then
      shapes {s with code := mixHash s.code (mixHash (hash name) (hash fs.length)), weight := s.weight+1+fs.length} es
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

private def feeHash (s : UInt64) : Fee → UInt64
  | .fixed n => mixHash s (hash n)
  | .exponent .. => mixHash s 643
  | .memory base _ _ rate => mixHash s (hash (base+rate+32))
  | _ => mixHash s 673

structure Site where
  line : Line
  term : UInt64
  full : UInt64
  operands : List Nat
  charges : List Nat
  weight : Nat
  next : Bool
  last : Nat := 0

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
  return {line := ⟨name,fees,value⟩,term := term.code,full,operands := term.reads.reverse, charges := (fees.foldl feeReads []).reverse,weight := term.weight,next := more}

private def insert (env : Symbols) (s : Site) (log : Log) : Log :=
  let mark := seen env log.size
  (s.operands.foldl mark (s.charges.foldl mark log)).push (some s)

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
      -- The role-specific encoding is already more concise than a call.
      let frame := match s.line.value with
        | .apply "unpack_bytes" .. => ErrorSyntax.recognize (.bind w ns rhs body)
        | _ => none
      match frame with
      | some f => log ++ Array.replicate (ErrorSyntax.roles f.val.copied).length (none : Option Site)
      | none => visit (env.insert (s.line.name.getD 0) log.size) (insert env s log) body
    | none =>
      let env' := ns.foldl (fun (m : Symbols) (n : Option Nat) => n.elim m m.erase) env
      visit env' (visit env (log.push none) rhs) body
  | .seq e tail =>
    match site none e tail with
    | some s => visit env (insert env s log) tail
    | none => visit env (visit env (log.push none) e) tail
  | .branch c a b => visit env (visit env (visit env log c) a) b
  | .andThen a b | .orElse a b | .whileDo a b => visit env (visit env log a) b
  | .forIn i a b | .builder i a b => visit (env.erase i) (visit env log a) b
  | .invoke _ es | .tuple es | .apply _ _ es => visitList env log es
termination_by structural e => e

private def visitList (env : Symbols) (log : Log) : List Expr → Log
  | [] => log
  | a::as => visitList env (visit env log a) as
termination_by structural es => es
end

def scan (e : Expr) : Log := visit {} #[] e

end Occurrences
end Decompiler.High.Outline
