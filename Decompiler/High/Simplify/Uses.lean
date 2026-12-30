import Decompiler.High.ExactMatch
import EvmLang.ErrorSyntax
import Decompiler.High.LocalTable
import Decompiler.High.Simplify.Reduction

/-!
A lexical use census. Siblings see the same enclosing dictionary,
not each other's declarations. A dynamic price can receive a name or
a short literal. Branch charges, writes and positions in compact
ranges still forbid expression substitution. These hints affect
profitability only; the checked rewriter separately enforces all
semantic conditions, even for an arbitrary census.
-/
namespace Decompiler.High.Simplify
open EvmLang EvmLang.High

structure Usage where
  reads : Nat := 0
  budget : Nat := 0
  priced : Bool := false
  zeroTest : Option String := none
  literal : Option Nat := none
  deriving Inhabited

namespace Usage

abbrev Census := Array Usage
private abbrev Env := LocalTable Nat

private def used (env : Env) (out : Census) (n budget : Nat) (price := false)
    (zeroTest : Option String := none) : Census :=
  match (env.get? n) with
  | some i => out.modify i fun prev =>
    -- Mark a branch price, write or compact tuple even on a later
    -- use. Only replay a literal when every use can receive a value.
    if prev.reads == 0 then {prev with reads := 1,budget,priced := price,zeroTest}
    else if prev.reads < 8 then {prev with reads := prev.reads+1, budget := min prev.budget budget, priced := price || prev.priced}
    else if budget == 0 then {reads := 8} else if price then {prev with priced := true} else prev
  | none => out

private def feeArg (env : Env) (out : Census) : Operand → Census
  | .const _ => out
  | .var n => used env out n 1 true

private def fee (env : Env) (out : Census) : Fee → Census
  | .fixed _ => out
  | .amount a | .exponent _ a => feeArg env out a
  | .branch n .. => used env out n 0
  | .memory _ p n _ => feeArg env (feeArg env out p) n
  | .returnRange _ a b n _ | .ranges _ a b n _ | .accountRange _ a b n _ =>
    feeArg env (feeArg env (feeArg env out a) b) n

/-- Do not destroy a checked compact message or a compact tuple range.
    Immediate cursor samples also read the mutable buffer. -/
private def possible : Expr → Bool
  | .apply "bool.word" [] [.var _] => true
  | .meter (_::_) (.apply _ _ args) => !args.any (fun a => match a with
      | .buffer | .apply "slice_zero_padded" .. => true
      | _ => false)
  | .meter (_::_) (.literal _) | .meter (_::_) (.var _) => true
  | _ => false

/-- A short tuple can absorb a small expression. Longer tuples get
    space only for charged, literal-headed results with compact atoms.
    Preserve the zero budget for long register ranges and loop seeds. -/
private def tupleBudget (paid : Bool) (xs : List Expr) : Nat :=
  if xs.length ≤ 3 then 8
  else if paid && xs.length ≤ 10 && xs.head?.any (· matches .literal (.uint _)) &&
      xs.all (fun x => match x with
        | .var _ => true
        | .literal (.uint k) => k.toNat < 65536
        | _ => false) then 7
  else 0

mutual
private def scan (env : Env) (out : Census) (budget : Nat) : Expr → Census
  | .literal _ | .buffer | .nextIter => out
  | .var n => used env out n budget
  | .meter fs (.tuple xs) => scanList env (fs.foldl (fee env) out) (tupleBudget true xs) xs
  | .meter fs e => scan env (fs.foldl (fee env) out) budget e
  -- A temporary used by a parallel copy can have a higher index
  -- than the register being updated. Moving it through that write
  -- would invalidate the lexical scope needed by the entire rewrite.
  | .assign n e => scan env (used env out n 0) 0 e
  | .setBuffer e | .exitLoop e => scan env out budget e
  | .loop _ e => scan env out 10 e
  | .bind w ns v body =>
    let frame : Option Nat := if let .meter _ (.apply "unpack_bytes" _ _) := v then
        match ExactMatch.frame (.bind w ns v body) with
        | some f => some (ErrorSyntax.roles f.val.copied).length
        | none => none
      else none
    match frame with
    | some n => out ++ Array.replicate n ({reads := 2} : Usage)
    | none =>
      let candidate := match w,ns with
        | false,[some n] => if possible v then some n else none
        | _,_ => none
      let index := out.size
      let info : Usage := match v with
        | .meter _ (.literal (.uint n)) => {literal := some n.toNat}
        | _ => {}
      let next := out.push (if candidate.isSome then info else {reads := 2})
      -- The RHS sees the old scope. Finish visiting it before updating
      -- the dictionary so a linear chain can reuse the same buckets.
      let seen := scan env next 12 v
      let locals := match candidate with
        | some n => env.insert n index
        | none => ns.foldl (fun (acc : Env) (x : Option Nat) => x.elim acc acc.erase) env
      -- A direct return has the entire line to itself. Keeping a
      -- large, single-use word solely to return its name adds one
      -- declaration without shortening the result expression.
      -- At the end of the scope a word-valued equality can also use
      -- the two units normally reserved for its outer conversion.
      let tail := match body with | .meter _ e => e | e => e
      let room := match candidate,tail with
        | some k,.var j => if k == j then 64 else 12
        | _,.apply "bool.word" [] [.apply "==" [] _]
        | _,.apply "bool.word" [] [.apply "!=" [] _] => 14
        | _,_ => 12
      scan locals seen room body
  | .branch c a b => scan env (scan env (scan env out 10 c) budget a) budget b
  | .andThen a b | .orElse a b | .seq a b | .whileDo a b =>
    scan env (scan env out budget a) budget b
  | .forIn n a b | .builder n a b => scan (env.erase n) (scan env out budget a) budget b
  | .tuple xs => scanList env out (tupleBudget false xs) xs
  | .invoke _ xs => scanList env out budget xs
  | .apply "==" [] [.literal (.uint k),.var n]
  | .apply "==" [] [.var n,.literal (.uint k)] =>
    used env out n (budget-2) false (if k == 0 then some "==" else none)
  | .apply "!=" [] [.literal (.uint k),.var n]
  | .apply "!=" [] [.var n,.literal (.uint k)] =>
    used env out n (budget-2) false (if k == 0 then some "!=" else none)
  | .apply op fs xs =>
    let left := budget - (fs.length + xs.length)
    -- One event topic can already take 66 columns. Preserve its
    -- surrounding expressions small. A register alias or a short
    -- constant can replace its name without adding another operation.
    let remaining := match op with
      | "evm.log1" | "evm.log2" | "evm.log3" | "evm.log4"
      | "evm.emit1" | "evm.emit2" | "evm.emit3" | "evm.emit4" | "evm.delegatecall_into"
      | "evm.callcode_into" | "evm.call_into" | "evm.staticcall_into" => 1
      -- Retain the identity of a decoded base even when the value
      -- is only sampled once. The ABI evidence can then name it.
      | "evm.calldataload" | "abi.element" | "abi.field" => 0
      -- A fixed offset or length inside a view can take the place
      -- of its name. Preserve a larger allowance when the parent
      -- already has space for both the length and the address.
      | "buffer.view" => max left 1
      | "overlay" => min 6 left
      | "abi.packed_store" => min 4 left
      | "bool.word" | "cast" => left - 2
      | _ => left
    scanList env out remaining xs
termination_by structural e => e

private def scanList (env : Env) (out : Census) (budget : Nat) : List Expr → Census
  | [] => out
  | a::as => scanList env (scan env out budget a) budget as
termination_by structural es => es
end

def count (body : Expr) : Census := scan {} #[] 12 body

mutual
private def size : Expr → Nat
  | .literal (.uint u) => if u.toNat < 65536 then 1 else if u.toNat < 2^32 then 5 else 24
  | .var _ => 1
  | .apply name fs es =>
    let extra := if name == "bool.word" || name == "cast" then 2 else 0
    1 + extra + fs.length + sizes es
  | _ => 1000
termination_by structural e => e

private def sizes : List Expr → Nat
  | [] => 0
  | e::es => size e + sizes es
termination_by structural es => es
end

/-- A short price can specialize a caller as well as the word itself.
    For shared procedures, keep a base as a parameter when its usage
    differs between sites. Pair the word with its saturated read count
    to distinguish repeated access patterns. This only schedules edits. -/
def specialize (uses : Census) : Bool := Id.run do
  if uses.size ≤ 96 then return true
  if uses.size > 512 then return false
  let mut once : List (Nat × Nat) := []
  let mut repeated : List (Nat × Nat) := []
  for entry in uses do
    if !entry.priced || entry.budget == 0 || entry.reads ≥ 8 then continue
    let some value := entry.literal | continue
    if value > 255 then continue
    let shape := (value,entry.reads)
    if repeated.contains shape then continue
    if once.contains shape then
      once := once.erase shape
      repeated := shape::repeated
    else
      if once.length + repeated.length ≥ 4 then return false
      once := shape::once
  return once.isEmpty

private def compares (n : Nat) : Expr → Bool
  | .apply _ [] [.var k,.literal _] | .apply _ [] [.literal _,.var k] => n == k
  | _ => false

/-- A direct result or a word being packed after literal setup can
    consume the comparison locally. Only inspect the next expression,
    never a later statement or a control-flow arm. -/
private def atHead (n : Nat) : Expr → Bool
  | .var k => n == k
  | .bind false _ (.meter _ (.literal _)) tail => atHead n tail
  | .meter _ e | .seq e _ | .bind _ _ e _ | .setBuffer e => atHead n e
  | .branch c _ _ | .andThen c _ | .orElse c _ => atHead n c
  | .apply _ _ xs | .tuple xs => any xs
  | _ => false
where
  any : List Expr → Bool
    | [] => false
    | h::t => atHead n h || any t

/-- A paid RHS leaves 12 - 3 - 2 units inside bool.word(x == 0).
    A branch leaves 10 - 2. When eliminating the first conversion
    would let the next pass push the whole word through intervening
    statements, keep a variable for the shared suffix instead. -/
private def keepParameter (n cost : Nat) (next : Option Usage) : Expr → Bool
  | .bind false [some k] (.meter _ (.apply "bool.word" [] [c])) tail =>
    cost ≤ 10 - 2 && compares n c && !(next.any (·.reads == 1) && atHead k tail)
  | _ => false

/-- Grant the extra room only at a full comparison. A smaller position
    inside another operator keeps the usual expression limit. -/
private def fits (value : Expr) (budget : Nat) (zeroTest : Option String)
    (n : Nat) (body : Expr) (next : Option Usage) : Bool :=
  budget > 0 &&
    (size value ≤ budget || (budget ≥ 12 - 3 - 2 && zeroTest.any fun op =>
      (Reduction.zeroPredicate? op value).any fun p =>
        size p.val ≤ budget && !keepParameter n (size value) next body))

/-- Extra room is available only for a specific, shorter comparison
    whose value, including failure, agrees under every local environment.
    This holds in either operand order. -/
private theorem fits_larger {value : Expr} {budget : Nat} {test : Option String}
    {n : Nat} {body : Expr} {next : Option Usage} (ok : fits value budget test n body next = true) (large : budget < size value) :
    ∃ op p, test = some op ∧ 7 ≤ budget ∧ size p ≤ budget ∧
      ∀ env, compute env (.apply op [] [value,.literal (.uint 0)]) = compute env p ∧
        compute env (.apply op [] [.literal (.uint 0),value]) = compute env p := by
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨_,small | ⟨room,op,key,r,_,bound,_⟩⟩ := ok
  · omega
  exact ⟨op,r.val,key,room,bound,r.property⟩

def allows (uses : Census) (specialize : Bool) (i : Nat) (value : Expr) (n : Nat) (body : Expr) : Bool :=
  match uses[i]? with
  | some ⟨0,_,_,_,_⟩ => true
  | some ⟨reads,budget,true,_,_⟩ => budget > 0 && match value with
    | .var _ => true
    -- A saturated zero stays one character in both the expressions
    -- and the price lists. Never override a zero budget or a shared
    -- procedure's decision to keep a priced parameter.
    | .literal (.uint v) => specialize && (reads < 8 || v == 0) && v.toNat ≤ 255
    | _ => false
  | some ⟨1,budget,_,zeroTest,_⟩ =>
    fits value budget zeroTest n body uses[i+1]?
  | some ⟨reads,budget,_,_,_⟩ =>
    match value with
    -- Keep a heavily shared word base as one name. Substituting the
    -- address at every use can hide a repeated field or copy sequence.
    | .literal (.uint v) => budget > 0 && v.toNat ≤ 255 && (reads < 8 || v.toNat < 32)
    | .var _ => budget > 0
    | _ => false
  | _ => false

end Usage
end Decompiler.High.Simplify
