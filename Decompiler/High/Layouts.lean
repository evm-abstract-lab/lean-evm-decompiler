import Decompiler.High.WordGuard
import Decompiler.High.Layouts.SelectorWord
import Decompiler.High.Layouts.Copies
import Lean.Data.Json
import Std.Data.HashMap

/-!
Calldata layout hints for the checked language AST. This is an observation,
never a replacement for any executed load, range check or type check.
In particular a 160-bit mask is compatible with both address and uint160,
and a byte-counted tail does not distinguish bytes from string.

Following the def-use tests of SigRec (§3, arXiv:2305.07067) and Gigahorse's
arrays.dl / structs.dl, correlate a head word, its relative base, the
length read, and a consumer. A second load alone cannot identify an array.
All paths here are reverse paths, just like the language's Span.
-/

namespace Decompiler.High.Layouts
open EvmLang EvmLang.High

private abbrev Env (α : Type) := Std.HashMap Nat α

private def bare : Expr → Expr
  | .meter _ e => bare e
  | e => e

/-- A nested guard leaves no normal continuation if both of its
    alternatives end the frame. A single reverting arm is insufficient. -/
private def ends : Expr → Bool
  | .meter _ e | .bind _ _ _ e | .seq _ e => ends e
  | .branch _ yes no => ends yes && ends no
  | .apply n _ _ =>
    ["revert", "invalid", "return", "stop", "evm.selfdestruct", "evm.bad_jump",
     "evm.bad_branch", "evm.stack_underflow"].contains n
  | _ => false

/-- An early failure differs from a normal terminal answer when looking
    for a decoder. Only follow the other arm through a failed guard. -/
private def aborts : Expr → Bool
  | .meter _ e | .bind _ _ _ e | .seq _ e => aborts e
  | .branch _ yes no => aborts yes && aborts no
  | .apply n _ _ =>
    match n with
    | "revert" | "invalid" | "evm.bad_jump" | "evm.bad_branch" | "evm.stack_underflow" => true
    | _ => false
  | _ => false

/-- Even a function that always reverts may have a real argument
    decoder. Distinguish its empty rejection arm from a block that
    decodes the fields and then constructs a diagnostic payload. -/
private def rejection (e : Expr) : Nat :=
  match bare e with
  | .apply "revert" [] [.literal (.bytes [])] => 2
  | _ => (aborts e).toNat

private def literal? (e : Expr) : Option Nat := do
  let .literal v := bare e | none
  return (← v.numeric).toNat

/-- Only a value traced to the top four bytes of calldata can dispatch.
    Keep the path of the *comparison*, even for a materialized 0/1 result. -/
private inductive Route where
  | other
  | firstWord
  | inputSize
  | hasSelector
  | selector
  | test (key : Nat) (positive : Bool) (path : Path)

private def invert : Route → Route
  | .test k p loc => .test k (!p) loc
  | _ => .other

private def routingOp (name : String) (v : Route) (n : Nat) (reversed : Bool)
    (path : Path) : Route :=
  match v with
  | .firstWord =>
    if !reversed && ((name == ">>" && n == 224) || (name == "/" && n == 2^224)) then
      .selector else .other
  | .inputSize =>
    if !reversed && name == ">" && n == 3 then .hasSelector else .other
  | .selector =>
    if name == "&" && n == 0xffffffff then .selector
    else if (name == "==" || name == "!=") && n < 2^32 then .test n (name == "==") path
    else .other
  | .test .. =>
    if n > 1 || (name != "==" && name != "!=") then .other
    else if (n == 0) == (name == "==") then invert v else v
  | _ => .other

/-- A copied record may have unknown high bytes. The executable test
    checks the record against the same literal as the selector. Use the
    selector comparison's own span for navigation, never the record's. -/
private def checksRecord (key : Nat) (e : Expr) : Bool :=
  match bare e with
  | .apply "==" [] [_,k] => literal? k == some key
  | _ => false

private def route (env : Env Route) (path : Path) : Expr → Route
  | .var i => env[i]?.getD .other
  | .meter _ e => route env (0::path) e
  -- A shared return can package a selector in its own local block.
  -- Evaluate the initializer in the outer scope, then follow only its
  -- immutable binding in the body. It may shadow the destination name.
  | .bind false [some i] value body =>
    route (env.insert i (route env (0::path) value)) (1::path) body
  | .apply "evm.calldatasize" [] [] => .inputSize
  | .andThen a b =>
    match route env (0::path) a with
    | .hasSelector => route env (1::path) b
    | .test k true loc => if checksRecord k b then .test k true loc else .other
    | _ => .other
  | .apply "evm.calldataload" [] [p] =>
    if literal? p == some 0 then .firstWord else .other
  | .apply "bool.word" [] [v] => route env (0::path) v
  | .apply "!" [] [v] | .apply "evm.iszero" [] [v] => invert (route env (0::path) v)
  | .apply name [] [a,b] =>
    if let some n := literal? a then routingOp name (route env (1::path) b) n true path
    else if let some n := literal? b then routingOp name (route env (0::path) a) n false path
    else .other
  | .branch c yes no =>
    match literal? yes, literal? no with
    | some 1, some 0 => route env (0::path) c
    | some 0, some 1 => invert (route env (0::path) c)
    | _,_ => .other
  | _ => .other

/-- Returning a routed local, even under charges, picks its initializer
    in the outer scope. Unrelated names still refer to their original
    values. This concerns dataflow in the hint, not branch reachability. -/
private theorem route_binding (env : Env Route) (p : Path) (fees : List Fee)
    (name use : Nat) (e : Expr) :
    route env p (.bind false [some name] e (.meter fees (.var use))) =
      if name = use then route env (0::p) e else env[use]?.getD .other := by
  by_cases h : name = use
  · subst use; simp [route]
  · simp [route,Std.HashMap.getElem?_insert,h]

/-- Follow only the actual lexical path into the selected arm. A
    cursor literal has to be written explicitly, and the prefix must
    not replace the buffer or hand it to a call with an output view. -/
private def outputView : String → Bool
  | "evm.call_into" | "evm.callcode_into" | "evm.delegatecall_into" | "evm.staticcall_into" => true
  | _ => false

mutual
private def untouched : Expr → Bool
  | .literal _ | .var _ | .buffer => true
  | .meter _ e => untouched e
  | .apply name _ args => !outputView name && untouchedArgs args
  | .branch c a b => untouched c && (ends a || untouched a) && (ends b || untouched b)
  | _ => false
termination_by structural e => e
private def untouchedArgs : List Expr → Bool
  | [] => true
  | a::as => untouched a && untouchedArgs as
termination_by structural es => es
end

private def initializes (e : Expr) : Bool := Id.run do
  let .setBuffer (.apply "overlay" [] [.buffer,.literal (.uint pos),
      .apply "pack_bytes" [.uint 256] [.literal (.uint base)]]) := bare e | return false
  return pos == 64 && 96 ≤ base.toNat && base.toNat ≤ 2^64

private def readyAfter (ready : Bool) (e : Expr) : Bool :=
  initializes e || (ready && untouched e)

private structure Arm where
  body : Expr
  path : Path
  shared : Bool := false
  ready : Bool := false
  /-- The seed returns the full bank. A menu arm returns only a tag
      and the changed slots, or terminates without a transfer. -/
  kept : Option Nat := some 0

private structure Entry extends Arm where
  key : Nat
  comparison : Path

/-- The last case can be a guard followed by the selected body.
    Only a closed opposite arm makes that continuation exclusive. -/
private def exclusive (env : Env Route) (p : Path) : Expr → Bool
  | .meter _ e => exclusive env (0::p) e
  | .branch c yes no => Id.run do
    let .test _ positive _ := route env (0::p) c | return false
    let .literal .unit := bare (if positive then yes else no) | return false
    return ends (if positive then no else yes)
  | _ => false

/-- A unit result of a statement continues at the next statement.
    Carry it through nested guards, including two distinct selectors
    leading to the very same body. A binding initializer has its own
    result, so the continuation does not cross into that expression. -/
private def selected (body : Expr) (path : Path) (after : Option Arm) (ready : Bool) : Arm :=
  match bare body, after with
  | .literal .unit, some a => a
  | _, _ => {body,path,ready}

private def chooser : Expr → Bool
  | .meter _ e | .bind _ _ _ e | .seq _ e => chooser e
  | .branch _ a b => !((literal? a).isSome && (literal? b).isSome)
  | _ => false

/-- Compute the cursor state on the same walk that finds each selector.
    A shared continuation keeps its own lexical entry state. -/
private def dispatch (env : Env Route) (p : Path) (after : Option Arm) (ready : Bool) : Expr → List Entry
  | .meter _ e => dispatch env (0::p) after ready e
  | .bind writable ns v body =>
    let next := match ns, writable with
      | [some id], false => env.insert id (route env (0::p) v)
      | _, _ => (ns.filterMap id).foldl (·.erase ·) env
    -- A shared return tail can put the entire dispatcher on the RHS
    -- of a binding. Do not count a materialized comparison twice.
    let inner := if chooser v then dispatch env (0::p) none ready v else []
    inner ++ dispatch next (1::p) after (readyAfter ready v) body
  | .seq g body =>
    let only := exclusive env (0::p) g
    let nextReady := readyAfter ready g
    let tail := selected body (1::p) after nextReady
    let tail := if only then tail else {tail with shared := true}
    -- A continuation which dispatches again can contain reads for a
    -- different selector. Do not classify it as a shared implementation.
    let later := if only then [] else dispatch env (1::p) after nextReady body
    let next := if later.isEmpty then some tail else none
    -- A terminating alternative can have selectors of its own even
    -- though none of them reach the following statement.
    dispatch env (0::p) next ready g ++ later
  | .branch c yes no =>
    let inside := ready && untouched c
    match route env (0::p) c with
    | .test k true loc => ⟨selected yes (1::p) after inside,k,loc⟩ :: dispatch env (2::p) after inside no
    | .test k false loc => ⟨selected no (2::p) after inside,k,loc⟩ :: dispatch env (1::p) after inside yes
    | _ => dispatch env (1::p) after inside yes ++ dispatch env (2::p) after inside no
  | _ => []

private inductive Source where
  | head (word : Nat)
  | field (word offset : Nat)
  | item (word stride offset readId : Nat)
  deriving BEq

/-- Equal widths do not imply equal encodings. The low 160 bits,
    sign extension from byte 19 and a high 20-byte prefix are distinct
    observations even though they all refer to exactly 160 bits. -/
private inductive Encoding where
  | low | signed | left
  deriving BEq, Inhabited, DecidableEq

/-- An unsigned shift followed by a zero check can validate the unused
    high bits. A shift by 256 is always zero, even on noncanonical words. -/
def paddingWidth (n : Nat) : Bool := 0 < n && n < 256 && n % 8 == 0

theorem paddingWidth_iff {k : EvmSemantics.UInt256} (ok : paddingWidth k.toNat = true)
    (v : EvmSemantics.UInt256) :
    pureValues ">>" [] [.uint v,.uint k] = some [.uint 0] ↔ v.toNat < 2^k.toNat := by
  change some [Scalar.uint (v.shiftRight k)] = some [Scalar.uint 0] ↔ _
  simp only [Option.some.injEq,List.cons.injEq,Scalar.uint.injEq,and_true]
  have zero (x : EvmSemantics.UInt256) : x = 0 ↔ x.toNat = 0 := by
    refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
    exact congrArg EvmSemantics.UInt256.mk (Fin.ext h)
  simp only [paddingWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [zero,EvmSemantics.UInt256.shiftRight,ite_eq_right (Nat.not_le.mpr ok.1.2)]
  change (v.val >>> k.val).val = 0 ↔ v.val.val < 2^k.val.val
  rw [Fin.shiftRight_val,Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
  simp

/-- A threshold paired with a multiplication may be the precise unsigned
    overflow limit. A power of two may instead check a width. -/
def productLimit (limit factor : Nat) : Bool :=
  1 < factor && factor < limit && limit != 2^limit.log2 &&
    limit == (EvmSemantics.UInt256.size - 1) / factor + 1

/-- This relates the exact comparison to the unbounded product. Neither
    source identity nor the declared type of the operand is a conclusion. -/
theorem productLimit_iff {op : String} {first : Bool} {k : EvmSemantics.UInt256}
    {test : WordGuard} {factor : Nat} (h : WordGuard.normalize op first k = some test)
    (ok : productLimit test.exclusive factor = true) (v : EvmSemantics.UInt256) :
    pureValues op [] (if first then [.uint v,.uint k] else [.uint k,.uint v]) =
      some [.boolean test.below] ↔ v.toNat * factor < EvmSemantics.UInt256.size := by
  simp only [productLimit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have positive : 0 < factor := Nat.lt_trans (by decide) ok.1.1.1
  rw [WordGuard.normalize_iff h v,ok.2,Nat.lt_succ_iff,Nat.le_div_iff_mul_le positive]
  have : 0 < EvmSemantics.UInt256.size := by decide
  omega

private structure Narrow where
  bits : Option Nat := none
  encoding : Encoding := .low
  boolean : Bool := false
  checkedWidth : Bool := false
  paddingOnly : Bool := false
  highSlice : Nat := 0
  arithmetic : Bool := false
  flagOnly : Bool := false
  conflict : Bool := false

private def Narrow.note (n : Narrow) (width : Nat) (encoding : Encoding := .low) : Narrow :=
  if width == 1 then
    -- A validated address may later be converted to a condition.
    -- That use does not declare it to be a Boolean ABI argument.
    if n.checkedWidth then n else {n with boolean := true, conflict := n.conflict || n.bits.isSome}
  else if n.checkedWidth && n.encoding != encoding then n
  else {n with
    bits := some width, encoding, paddingOnly := false,
    conflict := n.conflict || n.boolean || n.bits.any (fun w => w != width || n.encoding != encoding)}

/-- Checked multiplication often uses both a nonzero flag and the
    original operand as a divisor. The flag alone does not turn that
    number into a Boolean input. A guard comparing the same raw word
    with its canonical zero/one encoding is stronger evidence. -/
private def Narrow.boolHint (n : Narrow) : Bool :=
  n.boolean && (n.checkedWidth || (!n.arithmetic && !n.flagOnly))

private def Narrow.candidate (n : Narrow) : String :=
  if n.conflict then "unknown" else if n.boolHint then "bool" else
  match n.bits,n.encoding with
  | some 160,.low => "address"
  | some w,.low => "uint" ++ toString w
  | some w,.signed => "int" ++ toString w
  | some w,.left => "bytes" ++ toString (w/8)
  | none,_ => "unknown"

private structure FieldRead where
  offset : Nat
  path : Path
  name : Option Nat
  hint : Narrow := {}
  nested : Option Nat := none

private abbrev Resolve := Path → Option (Span × Span)

/-- A link needs the same occurrence in both projections. In particular,
    a surviving charge is not a position for its deleted operand. -/
private def visibleSpans (loc : Resolve) (path : Path) : Option (Span × Span) :=
  (loc path).filter fun (a,b) => a.first < a.past && b.first < b.past

private structure Use where
  role : String
  operation : String
  path : Path
  comparesZero : Bool := false
  factor : Option (Nat × Path) := none
  signBranch : Bool := false

private abbrev LocatedUse := Use × Span × Span

private def Use.locate (u : Use) (loc : Resolve) : Option LocatedUse :=
  (visibleSpans loc u.path).map (u,·)

private theorem Use.locate_iff (u v : Use) (loc : Resolve) (a b : Span) :
    u.locate loc = some (v,a,b) ↔
      u = v ∧ loc u.path = some (a,b) ∧ a.first < a.past ∧ b.first < b.past := by
  simp [locate,visibleSpans,Option.map_eq_some_iff,Option.filter_eq_some_iff,and_assoc]
  constructor
  · rintro ⟨_,_,found,formal,reading,rfl,rfl,rfl⟩
    exact ⟨rfl,found,formal,reading⟩
  · rintro ⟨rfl,found,formal,reading⟩
    exact ⟨_,_,found,formal,reading,rfl,rfl,rfl⟩

/-- Keep the source observation even if no witness survives. Resolve
    only on a tie or at publication, caching misses as well as hits. -/
private inductive Placement where
  | pending
  | resolved (site : Option LocatedUse)

private structure Anchor extends Use where
  placement : Placement := .pending

private def Anchor.locate (a : Anchor) (loc : Resolve) : Option LocatedUse :=
  match a.placement with
  | .pending => a.toUse.locate loc
  | .resolved site => site

private structure CheckedBound where
  path : Path
  op : String
  first : Bool
  constant : EvmSemantics.UInt256
  test : WordGuard
  scope : Path
  signBranch : Bool
  deriving BEq

private structure Param where
  word : Nat
  name : Option Nat
  path : Path
  hint : Narrow := {}
  base : Option Nat := none
  fields : List FieldRead := []
  -- Byte offsets inside a dynamically indexed element, excluding
  -- the length prefix. Fixed reads above stay relative to the base.
  elementFields : List FieldRead := []
  conditional : Bool := false
  stride : Option Nat := none
  item : Narrow := {}
  bounds : Bool := false
  copied : Bool := false
  indexed : Bool := false
  lengthUse : Bool := false
  conflict : Bool := false
  uses : List Anchor := []
  initialUses : List (Path × Use) := []
  bound : Option CheckedBound := none
  smallComparison : Option CheckedBound := none
  limitConflict : Bool := false
  packedWord : Bool := false
  nonzeroUse : Bool := false
  ifLengthsFit64 : Option (List Nat × String) := none
  paidCopy : Bool := false

private def Param.witness (a : Param) (stride : Nat) : Param :=
  {a with stride := some stride, conflict := a.conflict || a.stride.any (· != stride)}

private def Param.lengthRead (a : Param) := a.fields.find? (·.offset == 0)

/-- Captured identities, never a guess from an xN spelling. A scaled term
    retains its own length's origin, so two dynamic arguments cannot lend
    one another size evidence. Offset arithmetic below is word arithmetic. -/
private inductive Value where
  | unknown
  | num (n : Nat)
  | size (sub : Nat)
  | data
  | raw (src : Source)
  | zeroTest (src : Source)
  | nonzeroTest (src : Source)
  | truncated (src : Source) (width : Nat) (encoding : Encoding)
  | decided (holds : Bool)
  | compared (word : Nat) (bound : CheckedBound)
  | highPart (src : Source) (width : Nat)
  | signTest
  | sameBits (src : Source) (width : Nat) (encoding : Encoding) (equal padding : Bool)
  | base (word offset : Nat)
  | member (word field delta : Nat)
  | count (word field stride : Nat)
  | memberEnd (word field stride : Nat)
  | scaled (root : Option Nat) (stride delta : Nat)
  | indexed (word stride offset : Nat)
  | beforeData (word stride remaining : Nat)
  | endAt (word stride : Nat)
  | payload (word stride : Nat)
  | mem (id delta : Nat)
  | memAt (id delta stride : Nat) (root : Option Nat)
  | edit (change : Copies.Edit)
  | edits (writes : List Copies.Edit)
  | output (change : Option Copies.Edit)
  | paddedBytes (word : Nat)
  | byteEnd (id word : Nat)
  | packed (data : Copies.Stored)
  | cursorSlot
  | copiedSize (word : Nat) (following : Bool)
  | boundary (word : Nat) (ok : Bool)
  | memSlice (id delta stride : Nat) (indexed : Bool)
  | shared
  deriving BEq, Inhabited

/-- Original low-bit AND uses indexed by the exact owning meter in
    the checked expression. Multiple fees may share a single AST node.
    The extra evidence is optional when scanning a standalone document. -/
abbrev Masks := Std.HashMap Path (List (Nat × Nat))

/-- Preserve direct head aliases and exact integer arguments in the same
    order as the outgoing tuple. Two callers may have the same input
    slots but different saved return labels. No local memory identity
    or inferred width is part of the next arm's evidence. -/
private inductive Saved where
  | head (word : Nat)
  | low (word width : Nat)
  | constant (n : Nat)
  | payload (word : Nat)
  | other
  deriving BEq, Hashable

private def save : Value → Saved
  | .raw (.head i) => .head i
  | .truncated (.head i) w .low => .low i w
  | .num n => .constant n
  | .base i 32 => .payload i
  | _ => .other

private def Saved.value : Saved → Value
  | .head i => .raw (.head i)
  | .low i w => .truncated (.head i) w .low
  | .constant n => .num n
  -- A data pointer is useful only when joining an explicit self-edge.
  | .payload _ | .other => .unknown

private def bindSlots {α : Type} (read : α → Value) (start : Nat) (env : Env Value) :
    List α → Env Value
  | [] => env
  | v::rest => bindSlots read (start+1) (env.insert start (read v)) rest

private theorem slots_before {α : Type} (read : α → Value) (xs : List α)
    (env : Env Value) (first i : Nat) (lt : i < first) :
    (bindSlots read first env xs)[i]? = env[i]? := by
  induction xs generalizing first env with
  | nil => rfl
  | cons x xs ih =>
    rw [bindSlots,ih _ _ (by omega)]
    simp [Std.HashMap.getElem?_insert,show first ≠ i by omega]

private theorem slots_at {α : Type} (read : α → Value) (env : Env Value) (first : Nat)
    {xs : List α} {i : Nat} {v : α} (atSlot : xs[i]? = some v) :
    (bindSlots read first env xs)[first+i]? = some (read v) := by
  induction xs generalizing first env i with
  | nil => simp at atSlot
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atSlot
      subst v
      rw [Nat.add_zero,bindSlots,slots_before _ _ _ _ _ (by omega)]
      simp
    | succ i =>
      rw [List.getElem?_cons_succ] at atSlot
      rw [bindSlots,show first+i.succ = first+1+i by omega]
      exact ih _ _ atSlot

/-- The shape of a parameter is summarized over the whole decoder. A
    successful range check belongs to one incoming edge. -/
private abbrev CheckedHeads := List (Nat × Nat)

private structure Link where
  checked : CheckedHeads
  tag : Nat
  slots : List Saved
  signBranch : Bool
  varying : List Nat := []
  deriving BEq, Hashable

/-- A later region may reload an already decoded head directly from
    calldata. In that case the transfer need not carry the word. Keep
    the same literal tag, register order and per-caller visit limits.
    A signed split belongs to the edge even when all slots are dead. -/
private def link (checked : CheckedHeads) (reload signBranch : Bool) : List Value → Option Link
  | .num tag::args =>
    if reload || !checked.isEmpty || args.any (· matches .raw (.head _)) then some ⟨checked,tag,args.map save,signBranch,[]⟩ else none
  | _ => none

private theorem link_sign {checked reload signBranch vs jump}
    (ok : link checked reload signBranch vs = some jump) : jump.signBranch = signBranch ∧ jump.checked = checked := by
  unfold link at ok
  split at ok
  · split at ok <;> cases ok
    exact ⟨rfl,rfl⟩
  · contradiction

/-- An induction variable can visit several concrete values in one
    comparison. Preserve each exact register value for dispatch, but
    distinguish these changing inputs from a fixed numerical limit. -/
private def varyingSlots (i : Nat) : List Saved → List Saved → List Nat
  | .constant a :: xs, .constant b :: ys =>
    let more := varyingSlots (i+1) xs ys
    if a == b then more else i::more
  | _::xs, _::ys => varyingSlots (i+1) xs ys
  | _,_ => []

private def Link.arrive (prev : Option Link) (next : Link) : Link :=
  match prev with
  | none => next
  | some old =>
    if old.tag == next.tag then
      {next with varying := varyingSlots 1 old.slots next.slots}
    else next

private theorem Link.arrive_slots (prev : Option Link) (next : Link) :
    (arrive prev next).slots = next.slots ∧
      (arrive prev next).checked = next.checked ∧
      (arrive prev next).tag = next.tag := by
  cases prev with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some old =>
    unfold arrive
    by_cases eq : old.tag == next.tag <;> simp [eq]

private def Link.environment (jump : Link) : Env Value :=
  bindSlots Saved.value 1 (({} : Env Value).insert 0 (.num jump.tag)) jump.slots

/-- A retained operand goes back in its original register even when
    interleaved with unknowns. This applies directly to the full tuple
    rebuilt by `carried`, including the saved prefix. -/
private theorem link_slot {checked reload signBranch tag args jump i v}
    (ok : link checked reload signBranch (.num tag::args) = some jump) (seen : args[i]? = some v) :
    jump.environment[i+1]? = some (save v).value := by
  simp only [link] at ok
  split at ok
  · cases ok
    unfold Link.environment
    rw [Nat.add_comm i 1]
    apply slots_at
    simp [seen]
  · contradiction

/-- A shortened transfer supplies the tag and changed register interval.
    Reinsert only the preserved inputs of the *current* arm, in the same
    order as the certified parallel update. -/
private def carried (preserved : List Value) : List Value → List Value
  | [] => []
  | tag::args => tag::(preserved ++ args)

/-- Check every iteration independently of initial register values.
    The permitted destinations are literal scratch ranges and a fresh
    read of the unchanged cursor. A store via the induction variable
    fails this test even if its initial value is small. -/
private def cursorLoad (e : Expr) : Bool := Id.run do
  let .apply "unpack_bytes" [.uint 256] [.apply "slice_zero_padded" []
      [.buffer,.literal (.uint pos),.literal (.uint width)]] := bare e | return false
  return pos == 64 && width == 32

private def permittedAddress (cursors : List Nat) (size : Nat) (e : Expr) : Bool :=
  match bare e with
  | .literal (.uint pos) => pos.toNat+size ≤ 64
  | .var id => cursors.contains id
  | _ => false

private def permittedPairs (cursors : List Nat) : List Expr → Bool
  | [] => true
  | p :: _ :: more => permittedAddress cursors 32 p && permittedPairs cursors more
  | _ => false

private def permittedWrite (cursors : List Nat) : Expr → Bool
  | .apply "overlay" [] [.buffer,pos,.apply "pack_bytes" [.uint w] [_]] =>
    (w == 8 || w == 256) && permittedAddress cursors (w/8) pos
  | .apply "abi.packed_store" _ (.buffer::writes) => permittedPairs cursors writes
  | _ => false

mutual
private def preservesArrays (cursors : List Nat) : Expr → Bool
  | .literal _ | .var _ | .buffer | .nextIter => true
  | .meter _ e | .exitLoop e | .loop _ e => preservesArrays cursors e
  | .assign i e => !cursors.contains i && preservesArrays cursors e
  | .setBuffer e => permittedWrite cursors e && preservesArrays cursors e
  | .bind writable ns a b =>
    let remaining := cursors.filter fun i => !ns.contains (some i)
    let next := match writable,ns with
      | false,[some i] => if cursorLoad a then i::remaining else remaining
      | _,_ => remaining
    preservesArrays cursors a && preservesArrays next b
  | .seq a b | .andThen a b | .orElse a b => preservesArrays cursors a && preservesArrays cursors b
  | .branch c a b => preservesArrays cursors c &&
      (ends a || preservesArrays cursors a) && (ends b || preservesArrays cursors b)
  | .apply op _ args => !outputView op && stableArgs cursors args
  | .tuple args => stableArgs cursors args
  | _ => false
termination_by structural e => e
private def stableArgs (cursors : List Nat) : List Expr → Bool
  | [] => true
  | x::xs => preservesArrays cursors x && stableArgs cursors xs
termination_by structural es => es
end

private structure Facts where
  incoming : Option Link := none
  checked : CheckedHeads := []
  inLoop : Bool := false
  writable : List Nat := []
  links : List Link := []
  preserved : List Value := []
  masks : Masks := {}
  params : Std.HashMap Nat Param := {}
  conditional : Std.HashMap Nat Param := {}
  memory : Copies.Inventory := {}
  fresh : Nat := 0
  guarded : Bool := false
  redirected : Bool := false
  branchUses : Bool := false
  resolveUses : Option Resolve := none
  inventoried : Bool := false
  scope : Path := []
  signBranch : Bool := false

private abbrev Scan := StateM Facts

private def resetMemory (s : Facts) : Facts :=
  {s with memory := s.memory.clear}

-- The header itself can be the result of loading a previous length.
private def stored : Value → Copies.Stored
  | .memAt id 32 32 (some i) => .cursor id i 32
  | .byteEnd id i => .cursor id i 1
  | .mem id off => .fixed id off
  | .raw (.field i 0) => .header i false
  | .copiedSize i _ => .header i true
  | _ => .other

private def edit : Value → Value → Copies.Edit
  | .num 64,.packed (.cursor id i k) => .reserve id i k
  | .num 64,.packed (.fixed id n) => .fixed id n
  | .num off,.packed _ => if off + 32 ≤ 64 then .scratch else .unknown
  | .mem id off,.payload i k => .payload id off i k
  | .mem id off,.packed (.header i borrowed) => .constant id off (some (i,borrowed))
  | .mem id off,_ => .constant id off none
  | .memAt id off k (some i),v => .scaled id off i k (v matches .packed _)
  | _,_ => .unknown

/-- Packed stores always write a whole word for each address/value
    pair, even when a field has a shorter logical width. -/
private def scratch : List Value → Bool
  | [] => true
  | .num pos :: _ :: rest => pos+32 ≤ 64 && scratch rest
  | _ => false

private def packedEdits : List Value → List Copies.Edit
  | p::v::rest => edit p (.packed (stored v)) :: packedEdits rest
  | [] => []
  | _ => [.unknown]

private def operandOf : Expr → Option Operand
  | .literal (.uint v) => some (.const v.toNat)
  | .var id => some (.var id)
  | _ => none

/-- Only a direct calldata copy with its own expansion fee can
    release an unbounded reservation. Match both operands. -/
private def chargedCopy (fees : List Fee) (e : Expr) : Bool := Id.run do
  let .setBuffer (.apply "overlay" [] [.buffer,pos,.apply "slice_zero_padded" []
      [.apply "evm.calldata" [] [],_,count]]) := e | return false
  let some dst := operandOf pos | return false
  let some size := operandOf count | return false
  return fees.contains (.memory 3 dst size 3)

private def install (s : Facts) (e : Expr) (v : Value) (charged : Bool) : Facts :=
  match bare e,v with
  | .apply "abi.packed_store" _ (.buffer::_),.edits changes =>
    {s with memory := changes.foldl (fun m edit => m.apply edit) s.memory}
  | .apply "overlay" [] [.buffer,_,_],.edit change
  | .apply "abi.packed_store" _ (.buffer::_),.edit change =>
    {s with memory := s.memory.apply change charged}
  | _,_ => resetMemory s

private def cursorRead : Scan Value := do
  let s ← get
  if let some id := s.memory.current then return .mem id 0
  let id := s.fresh
  set {s with memory := s.memory.sample id,fresh := id+1}
  return .mem id 0

private def quotient (op : String) : Bool := op == "/" || op == "%"

private def Use.equality (u : Use) : Bool := u.operation == "==" || u.operation == "!="

private def Use.stronger (u prev : Use) : Bool :=
  (prev.signBranch && !u.signBranch) || (prev.signBranch == u.signBranch &&
    ((u.comparesZero && !prev.comparesZero) ||
      (u.role == "zero" && u.comparesZero && u.equality && !prev.equality) ||
      (quotient u.operation && !quotient prev.operation)))

/-- Keep the strongest source observation for conflict checks, and the
    strongest visible occurrence separately. Folding away a division
    must not hide a surviving order test. Never transfer an operation's
    classification to a different span. -/
private def Anchor.replacement? (prev : Anchor) (u : Use) (resolve : Option Resolve) :
    Option Anchor := do
  let better := u.stronger prev.toUse
  let some loc := resolve | if better then some ⟨u,.pending⟩ else none
  let source := if better then u else prev.toUse
  let prior := prev.locate loc
  if prior.any (fun site => !u.stronger site.1) then
    if !better && (prev.placement matches .resolved _) then return ← none
    return ⟨source,.resolved prior⟩
  return ⟨source,.resolved (u.locate loc <|> prior)⟩

private theorem Anchor.replacement_spec (prev : Anchor) (u : Use) (loc : Resolve) :
    let next := (prev.replacement? u (some loc)).getD prev
    next.toUse = (if u.stronger prev.toUse then u else prev.toUse) ∧
      next.locate loc = (if (prev.locate loc).any (fun site => !u.stronger site.1)
        then prev.locate loc else u.locate loc <|> prev.locate loc) := by
  cases prev with
  | mk source placement =>
    cases placement with
    | pending =>
      cases used : (source.locate loc).any (fun site => !u.stronger site.1) <;>
        simp [replacement?,locate,used]
    | resolved site =>
      cases better : u.stronger source <;>
        cases used : site.any (fun found => !u.stronger found.1) <;>
        simp [replacement?,locate,better,used]

private def update (i : Nat) (f : Param → Param) : Scan Unit := do
  modify fun s =>
    match s.params[i]? with
    | none => s
    | some a => {s with params := s.params.insert i (f a)}

/-- Test the actual incoming edge as well as the decoder summary.
    Replaying a block with a more informative final summary cannot
    authorize a masked operand that precedes its width check. -/
private def checkedLow (s : Facts) (i w : Nat) : Bool :=
  s.checked.contains (i,w) &&
    s.params[i]?.any fun p =>
      !p.conflict && !p.hint.conflict && p.hint.checkedWidth &&
        p.hint.encoding == .low && p.hint.bits == some w

private theorem checkedLow_mem {s : Facts} {i w}
    (ok : checkedLow s i w = true) : (i,w) ∈ s.checked := by
  exact List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp ok).1

/-- A successful check must concern the actual input word. A layout
    hint by itself does not establish that hypothesis. -/
theorem address_key_eq (x : EvmSemantics.UInt256) (fits : x.toNat < 2^160) :
    pureValues "cast" [.address] [.uint x] = some [.uint x] := by
  have eq : addressWord x = x := by
    apply congrArg EvmSemantics.UInt256.mk
    apply Fin.ext
    change (x.toNat &&& (2^160-1)) % EvmSemantics.UInt256.size = x.toNat
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow fits,
      Nat.mod_eq_of_lt (show x.toNat < EvmSemantics.UInt256.size from x.val.isLt)]
  change some [Scalar.uint (addressWord x)] = some [.uint x]
  rw [eq]

/-- The scalar observation is about the actual value at a use, with
    the corresponding path condition as a hypothesis. This also covers
    unsigned casts and a low mask in either operand order. -/
theorem low_operand_eq (x mask : EvmSemantics.UInt256) (w : Nat)
    (lo : 0 < w) (hi : w ≤ 256) (bits : mask.toNat = 2^w-1) (fits : x.toNat < 2^w) :
    pureValues "cast" [.uint w] [.uint x] = some [.uint x] ∧
    (x &&& mask) = x ∧ (mask &&& x) = x := by
  have small : EvmSemantics.UInt256.ofNat x.toNat = x := by
    apply congrArg EvmSemantics.UInt256.mk
    apply Fin.ext
    exact Nat.mod_eq_of_lt x.val.isLt
  have eq : x.toNat &&& mask.toNat = x.toNat := by
    rw [bits,Nat.and_two_pow_sub_one_of_lt_two_pow fits]
  refine ⟨?_,?_,?_⟩
  · have cast : pureValues "cast" [.uint w] [.uint x] =
        some [.uint (.ofNat (x.toNat % 2^w))] := by
      conv => lhs; unfold pureValues valueEval; arg 1; whnf
      simp only [lo,hi,decide_true,Bool.and_self]
      rfl
    rw [cast,Nat.mod_eq_of_lt fits,small]
  · change EvmSemantics.UInt256.ofNat (x.toNat &&& mask.toNat) = x
    rw [eq,small]
  · change EvmSemantics.UInt256.ofNat (mask.toNat &&& x.toNat) = x
    rw [Nat.and_comm,eq,small]

/-- These are direct operand uses, independent of any source-level
    signature. In particular arithmetic alone does not determine an
    integer type. Keep one physical witness for each distinct role.
    Storage values, zero tests and modular operands supplement the
    branch-local publication scan only. A join must still preserve the
    original direct uses observed before choosing the structure. -/
private def role (op : String) (path : Path) (kind : String) (zero : Bool)
    (value : Value) (factor : Option Nat := none) : Scan Unit := do
  let s ← get
  let some i := (match value with
    | .raw (.head i) => some i
    | .truncated (.head i) w .low => if checkedLow s i w then some i else none
    | _ => none) | return ()
  let signBranch := s.signBranch
  let factor := factor.map (·,s.scope)
  let resolve := s.resolveUses
  update i fun a =>
    let use : Use := ⟨kind,op,path,zero,factor,signBranch⟩
    match a.uses.find? (·.role == kind) with
    | none => {a with uses := ⟨use,.pending⟩::a.uses}
    | some prev =>
      match prev.replacement? use resolve with
      | none => a
      | some chosen => {a with uses := a.uses.map fun u => if u.role == kind then chosen else u}

private def hasLiteralZero (terms : List Expr) : Bool :=
  terms.any fun e => literal? e == some 0

private def roles (op : String) (path : Path) (terms : List Expr) (args : List Value) : Scan Unit := do
  let record := fun kind v => role op path kind false v
  match op,args with
  | "==",[.truncated (.head i) w .low,.num 0] | "==",[.num 0,.truncated (.head i) w .low]
  | "!=",[.truncated (.head i) w .low,.num 0] | "!=",[.num 0,.truncated (.head i) w .low] =>
    -- A continuation may mask a register which the decoder has
    -- already validated. Only a known low encoding that fits the
    -- mask makes this a zero test on the complete input word.
    let s ← get
    if s.branchUses && w > 1 then
      if let some p := s.params[i]? then
        if p.hint.bits.any (fun b => b ≤ w && checkedLow s i b) then
          role op path "zero" (hasLiteralZero terms) (.raw (.head i))
  | "==",[a,.num 0] | "==",[.num 0,a] | "!=",[a,.num 0] | "!=",[.num 0,a] =>
    if (← get).branchUses then role op path "zero" (hasLiteralZero terms) a
  | "evm.slt",[a,.num 0] | "evm.sgt",[.num 0,a] | "evm.slt",[.num 0,a] | "evm.sgt",[a,.num 0] =>
    role op path "signed" (hasLiteralZero terms) a
  | "evm.slt",[a,b] | "evm.sgt",[a,b] | "evm.sdiv",[a,b] | "evm.smod",[a,b] =>
    record "signed" a
    record "signed" b
  -- Distinct expressions may preserve one input word. In particular a
  -- loop counter that starts at zero can make (x + i) share x's origin
  -- on entry, without making the source order comparison disappear.
  | "<",[a,b] | ">",[a,b] | "<=",[a,b] | ">=",[a,b] | "/",[a,b] | "%",[a,b] =>
    record "unsigned" a
    record "unsigned" b
  | "*",[a,.num k] | "*",[.num k,a] => role op path "arithmetic" false a (some k)
  | "+",[a,b] | "-",[a,b] | "*",[a,b] =>
    record "arithmetic" a
    record "arithmetic" b
  | "evm.addmod",[a,b,m] | "evm.mulmod",[a,b,m] =>
    if (← get).branchUses then
      record "modular" a
      record "modular" b
      record "modular" m
  | "evm.call_into",g::account::value::_ | "evm.callcode_into",g::account::value::_ =>
    record "gas" g
    record "account" account
    record "value" value
  | "evm.delegatecall_into",g::account::_ | "evm.staticcall_into",g::account::_ =>
    record "gas" g
    record "account" account
  | "evm.balance",[a] | "evm.extcodesize",[a] | "evm.extcodehash",[a]
  | "evm.accountCode",[a] | "evm.selfdestruct",[a] => record "account" a
  | "evm.create_from",v::_ | "evm.create2_from",v::_ => record "value" v
  | "slot.mapping",[_,key] => record "mappingKey" key
  | "slot.array",[_,idx] | "abi.element",[_,idx] => record "index" idx
  | "evm.sstore",[k,v] | "evm.tstore",[k,v] =>
    record "slot" k
    if (← get).branchUses then record "stored" v
  | "evm.sload",[k] | "evm.tload",[k] => record "slot" k
  | _,_ => pure ()

private def memberShape (i off stride : Nat) : Scan Unit :=
  update i fun a =>
    {a with fields := a.fields.map fun f =>
      if f.offset != off then f
      else if f.nested.any (· != stride) then {f with hint := {conflict := true}}
      else {f with nested := some stride}}

private def revise (origin : Source) (f : Narrow → Narrow) : Scan Unit :=
  match origin with
  | .head i => update i fun a => {a with hint := f a.hint}
  | .field i off => update i fun a =>
    {a with fields := a.fields.map fun t =>
      if t.offset == off then {t with hint := f t.hint} else t}
  | .item i stride off _ => update i fun a =>
    if a.stride != some stride then a
    else if stride ≤ 32 then {a with item := f a.item}
    else {a with elementFields := a.elementFields.map fun t =>
      if t.offset == off then {t with hint := f t.hint} else t}

private def narrow (origin : Source) (w : Nat) : Scan Unit :=
  revise origin (·.note w)

/-- A width check against the same word on the continuing arm is
    stronger evidence than a later nonzero test. For an array value
    the source comparison includes the individual read identity. -/
private def validated (origin : Source) (w : Nat) (encoding : Encoding) (padding : Bool) : Scan Unit :=
  revise origin fun n =>
    if w == 1 then {n with boolean := true, checkedWidth := true, conflict := n.conflict || n.bits.isSome}
    else if n.checkedWidth && (n.bits != some w || n.encoding != encoding) then {n with conflict := true}
    else {(n.note w encoding) with
      checkedWidth := true, paddingOnly := padding && (n.bits.isNone || n.paddingOnly)}

private def head (word : Nat) (name : Option Nat) (path : Path) : Scan Value := do
  -- Do not emit a rounded byte offset in JSON or allocate an array with
  -- one slot per unobserved word for a sparse input.
  if 4 + word*32 ≥ 2^53 then return .unknown
  modify fun s => {s with params := s.params.insertIfNew word {word,name,path,conditional := s.guarded}}
  return .raw (.head word)

/-- Two indexed elements with identical stride and field position may
    have different indices. Keep a distinct identity for each load.
    Only the summary of observations is grouped by layout. -/
private def indexedRead (i stride off : Nat) : Scan Value := do
  let id := (← get).fresh
  modify fun s => {s with fresh := id+1}
  return .raw (.item i stride off id)

private def load (address : Value) (name : Option Nat) (path : Path) : Scan Value := do
  match address with
  | .num p =>
    if p % 32 == 4 then head ((p-4)/32) name path else return .unknown
  | .base i off =>
    if off % 32 != 0 || off ≥ 2^53 then return .unknown
    update i fun a => if a.fields.any (·.offset == off) then a else
      {a with fields := {offset := off,path,name} :: a.fields}
    return .raw (.field i off)
  | .member i off 0 => return .count i off 1
  | .indexed i stride off =>
    update i fun a =>
      if a.lengthRead.isNone then a else
      let seen := {(a.witness stride) with indexed := true}
      if stride ≤ 32 || seen.conflict || seen.elementFields.any (·.offset == off) then seen
      else {seen with elementFields := {offset := off,path,name} :: seen.elementFields}
    indexedRead i stride off
  | _ => return .unknown

/-- When a head offset and its own scaled length are added first,
    the expression still lacks the selector and length word (36 bytes).
    A previously rebased head already includes the selector. Accept
    only an exact completion, including split additions of 4 and 32. -/
private def addToEnd (i stride remaining amount : Nat) : Value :=
  if amount == remaining then .endAt i stride
  else if amount < remaining then .beforeData i stride (remaining - amount)
  else .unknown

private def addN (v : Value) (n : Nat) : Value :=
  let plus := fun k : Nat => (k + n) % EvmSemantics.UInt256.size
  match v with
  | .num x => .num (plus x)
  | .size sub => if n ≤ sub then .size (sub-n) else .unknown
  | .raw (.head i) => if n ≥ 4 then .base i (n-4) else if n == 0 then v else .unknown
  | .base i off => .base i (plus off)
  | .member i off p => .member i off (plus p)
  | .beforeData i k remaining => addToEnd i k remaining n
  | .indexed i k off =>
    if off+n < k && (off+n)%32 == 0 then .indexed i k (off+n) else .unknown
  | .mem id off => .mem id (plus off)
  | .memAt id off k root => .memAt id (plus off) k root
  | .scaled r stride off => .scaled r stride (plus off)
  | _ => if n == 0 then v else .unknown

private def scale (v : Value) (k : Nat) : Value :=
  if let .num n := v then .num (k*n % EvmSemantics.UInt256.size)
  else if k == 0 || k ≥ 2^53 || (k != 1 && k%32 != 0) then .unknown
  else
    match v with
    | .raw (.field i 0) | .copiedSize i _ => .scaled (some i) k 0
    | .scaled (some i) 1 off => .scaled (some i) k ((off*k)%EvmSemantics.UInt256.size)
    | .count i off 1 => .count i off k
    | _ => .scaled none k 0

private def plus (a b : Value) : Value :=
  match a,b with
  | .num n, v | v, .num n => addN v n
  -- Optimizers also add the outer and inner *relative* offsets
  -- before adding the selector width. Normalize in the word domain.
  | .raw (.head i), .raw (.field j off) | .raw (.field j off), .raw (.head i) =>
    if i == j then .member i off (EvmSemantics.UInt256.size - 4) else .unknown
  | .base i 0, .raw (.field j off) | .raw (.field j off), .base i 0 =>
    if i == j then .member i off 0 else .unknown
  | .member i off 32, .count j p k | .count j p k, .member i off 32 =>
    if i == j && off == p then .memberEnd i off k else .unknown
  | .base i 32, .raw (.field j 0) | .raw (.field j 0), .base i 32 =>
    if i == j then .endAt i 1 else .unknown
  | .raw (.head i), .scaled (some j) k delta | .scaled (some j) k delta, .raw (.head i) =>
    if i == j then addToEnd i k 36 delta else .unknown
  | .base i off, .scaled root k delta | .scaled root k delta, .base i off =>
    let n := (off + delta) % EvmSemantics.UInt256.size
    if root == some i then addToEnd i k 32 n
    else if root.isNone && n ≥ 32 && n - 32 < k && n%32 == 0 then .indexed i k (n-32)
    else .unknown
  | .mem id off, .raw (.field i 0) | .raw (.field i 0), .mem id off =>
    .memAt id off 1 (some i)
  | .mem id 0, .paddedBytes i | .paddedBytes i, .mem id 0 => .byteEnd id i
  | .mem id off, .scaled root k delta | .scaled root k delta, .mem id off =>
    .memAt id ((off + delta) % EvmSemantics.UInt256.size) k root
  | _,_ => .unknown

private def extent (v : Value) (i : Nat) : Option Nat :=
  match v with
  | .raw (.field j 0) => if i == j then some 1 else none
  | .scaled (some j) k 0 => if i == j then some k else none
  | _ => none

private def window (xs pos count : Value) : Scan Value := do
  let xs ← match xs with
    | .edit .scratch => do
      let s ← get
      pure (if s.memory.positioned then Value.shared else .unknown)
    | _ => pure xs
  match xs,pos,count with
  | .data,.base i 32,n =>
    let some k := extent n i | return .unknown
    update i fun a => {(a.witness k) with copied := true}
    return .payload i k
  | .data,.member i off 32,.count j p k =>
    if i == j && off == p then memberShape i off k
    return .unknown
  | .shared,.num 64,.num 32 => return .cursorSlot
  | .shared,.memAt id off k none,.num 32 => return .memSlice id off k true
  | .shared,.mem id off,.num 32 => return .memSlice id off 32 false
  | _,_,_ => return .unknown

/-- Recover the exact number of bits set in a proper, byte-aligned
    high prefix. The low part must consist entirely of zeros. -/
def prefixBits? (m : Nat) : Option Nat :=
  let suffix := EvmSemantics.UInt256.size - m
  let drop := suffix.log2
  if 0 < drop ∧ drop < 256 ∧ drop%8 = 0 ∧ suffix = 2^drop then some (256-drop) else none

/-- This checks the arithmetic recognized by the analyzer. The source
    declaration of an argument is not part of the conclusion. -/
theorem prefixBits_sound {m n : Nat} (ok : prefixBits? m = some n) :
    0 < n ∧ n < 256 ∧ n%8 = 0 ∧ m = EvmSemantics.UInt256.size - 2^(256-n) := by
  unfold prefixBits? at ok
  dsimp only at ok
  split at ok
  · rename_i test
    have size := Option.some.inj ok
    obtain ⟨positive,small,_,power⟩ := test
    have drop : 256-n = (EvmSemantics.UInt256.size-m).log2 := by omega
    rw [drop,← power]
    have nonzero : 0 < EvmSemantics.UInt256.size-m := by
      rw [power]
      exact Nat.pow_pos (by decide)
    omega
  · contradiction

private def mask (src : Source) (m : Nat) : Scan Value := do
  let w := Nat.log2 (m+1)
  if 0 < w && w < 256 && w%8 == 0 && m+1 == 2^w then
    narrow src w
    return .truncated src w .low
  -- Clearing a low-order suffix is common in generic arithmetic.
  -- Infer bytesN only if a guard compares this exact high prefix with
  -- the original word and the other arm terminates.
  if let some bits := prefixBits? m then
    return .truncated src bits .left
  return .unknown

private def numericUse : Value → Scan Unit
  | .raw src => revise src fun n => {n with arithmetic := true}
  | _ => pure ()

private def boundUse (op : String) (i stride : Nat) : Scan Value := do
  if ["<",">","<=",">=","evm.slt","evm.sgt"].contains op then
    update i fun a => {(a.witness stride) with bounds := true}
  return .unknown

private def binary (name : String) (a b : Value) : Scan Value := do
  match name with
  | "*" | "/" | "%" | "evm.sdiv" | "evm.smod" | "+" | "-" =>
    numericUse a
    numericUse b
  | _ => pure ()
  match name,a,b with
  | "==",.num x,.num y => return .decided (x == y)
  | "!=", .num x,.num y => return .decided (x != y)
  | "+",x,y =>
    let result := plus x y
    if let .endAt i _ := result then update i fun a => {a with lengthUse := true}
    return result
  | ">",.raw (.field i 0),.num n | "<",.num n,.raw (.field i 0) =>
    return if n ≤ 2^64 then .boundary i false else .unknown
  | "<=",.raw (.field i 0),.num n | ">=",.num n,.raw (.field i 0) =>
    return if n ≤ 2^64 then .boundary i true else .unknown
  | "|",.boundary i false,_ | "|",_,.boundary i false => return .boundary i false
  | "==",.boundary i success,.num 0 | "==",.num 0,.boundary i success => return .boundary i (!success)
  | "!=", .boundary i success,.num 0 | "!=", .num 0,.boundary i success => return .boundary i success
  -- The tracker can leave a plain input where arithmetic used to
  -- compute the same word. Carry the origin to its surviving uses.
  | "%",_,.num 1 | "evm.smod",_,.num 1 => return .num 0
  | "-",.raw src,.num 0 | "|",.raw src,.num 0 | "|",.num 0,.raw src
  | "^",.raw src,.num 0 | "^",.num 0,.raw src | ">>",.raw src,.num 0 | "<<",.raw src,.num 0
  | "/",.raw src,.num 1 | "evm.sdiv",.raw src,.num 1 => return .raw src
  | "-",.copiedSize i true,.num 1 => return .scaled (some i) 1 (EvmSemantics.UInt256.size-1)
  | "-",.size 0,.num n => return .size n
  | "-",.num x,.num y => return .num ((x + EvmSemantics.UInt256.size - y) % EvmSemantics.UInt256.size)
  | "-",.mem id off,.num n => return addN (.mem id off) (EvmSemantics.UInt256.size - n)
  | "-",.memAt id off k root,.num n =>
    return addN (.memAt id off k root) (EvmSemantics.UInt256.size - n)
  | "*",.num k,x | "*",x,.num k => return scale x k
  | "<<",x,.num n => if n < 256 then return scale x (2^n) else return .num 0
  | "&",.highPart src k,.num m | "&",.num m,.highPart src k =>
    if m != 0 then revise src fun h => {h with highSlice := max h.highSlice k}
    return .unknown
  | ">>",.raw src,.num n => return if paddingWidth n then .highPart src n else .unknown
  | op,.highPart src w,.num 0 | op,.num 0,.highPart src w =>
    if op == "==" || op == "!=" then return .sameBits src w .low (op == "==") true
    return .unknown
  | "evm.sgt",_,.num 0 | "evm.sgt",.num 0,_ | "evm.slt",_,.num 0 | "evm.slt",.num 0,_ =>
    return .signTest
  | "==",.signTest,.num 0 | "==",.num 0,.signTest
  | "!=",.signTest,.num 0 | "!=",.num 0,.signTest => return .signTest
  | "&",.raw src,.num n | "&",.num n,.raw src => mask src n
  | "evm.signextend",.num i,.raw src =>
    -- EVM counts from the least significant byte, starting at zero.
    -- At 31 or above the operation is the identity for every word.
    if i ≥ 31 then return .raw src
    let w := 8*(i+1)
    revise src (·.note w .signed)
    return .truncated src w .signed
  | op,.truncated src w code,.raw other | op,.raw other,.truncated src w code =>
    if src == other && (op == "==" || op == "!=") then return .sameBits src w code (op == "==") false
    return .unknown
  | "==",.raw src,.num 0 | "==",.num 0,.raw src => return .zeroTest src
  | "!=",.raw src,.num 0 | "!=",.num 0,.raw src => return .nonzeroTest src
  | "==",.zeroTest src,.num 0 | "==",.num 0,.zeroTest src => return .nonzeroTest src
  | op,.endAt i k,.size 0 | op,.size 0,.endAt i k => boundUse op i k
  -- With no multiplication the length word can initially look like
  -- an offset to member zero. The end test then compares
  -- (base + load(base)) + 32 with the size of this same calldata.
  -- Preserve the possible nested-member use until the comparison.
  | op,.member i 0 32,.size 0 | op,.size 0,.member i 0 32 => boundUse op i 1
  | op,.memberEnd i off k,.size 0 | op,.size 0,.memberEnd i off k =>
    if ["<",">","<=",">=","evm.slt","evm.sgt"].contains op then memberShape i off k
    return .unknown
  | _,_,_ => return .unknown

/-- Saved equality tests agree with the exact word comparison of
    the fixed language. Neither comparison operates on a printed name. -/
private theorem return_test (s : Facts) (a b : EvmSemantics.UInt256) :
    (binary "==" (.num a.toNat) (.num b.toNat)).run s = (.decided (a == b),s) ∧
    pureValues "==" [] [.uint a,.uint b] = some [.boolean (a == b)] := by
  have same : (a.toNat == b.toNat) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => congrArg EvmSemantics.UInt256.mk (Fin.ext h),fun h => h ▸ rfl⟩
  constructor
  · rw [← same]; rfl
  · rfl

/-- Keep the original comparison as witness. A raw value dispatched
    through a small interval often indexes an enum or jump table even
    when it subsequently participates in full-width arithmetic. -/
private def comparison (op : String) (path : Path) (terms : List Expr) (i k : Nat) (first : Bool) : Scan Value := do
  let some test := WordGuard.normalize op first (.ofNat k) | return .unknown
  unless 0 < test.exclusive && test.exclusive < EvmSemantics.UInt256.size do return .unknown
  let check : CheckedBound := ⟨path,op,first,.ofNat k,test,(← get).scope,(← get).signBranch⟩
  -- The operation was already recorded as an unsigned use. An input
  -- which advanced on the backedge cannot supply a literal limit.
  if let some (Expr.var n) := terms[if first then 1 else 0]? then
    if (← get).incoming.any (fun hop => hop.varying.contains n) then return .unknown
  if test.exclusive > 1 && test.exclusive ≤ 2^248 then
    update i fun a => {a with
      limitConflict := a.limitConflict || a.smallComparison.any (·.test.exclusive != test.exclusive),
      smallComparison := a.smallComparison <|> some check}
  return .compared i check

private def operation (op : String) (fs : List Field) (terms : List Expr) (args : List Value)
    (name : Option Nat) (path : Path) : Scan Value := do
  if fs.isEmpty && !(← get).params.isEmpty then roles op path terms args
  match op,fs,args with
  | "evm.calldatasize",[],[] => return .size 0
  | "evm.calldata",[],[] => return .data
  | "evm.calldataload",[],[v] => load v name path
  | "abi.head",[],[.num i] => head i name path
  | "abi.element",[],[p,i] | "abi.field",[],[p,i] => load (plus p (scale i 32)) name path
  -- A materialized nonzero test is the normalized double ISZERO.
  -- Testing the original word in a branch alone gives no such hint.
  | "bool.word",[],[.nonzeroTest src] =>
    if let .head i := src then update i fun a => {a with nonzeroUse := true}
    narrow src 1
    return .truncated src 1 .low
  | "bool.word",[],[v] => return v
  | "evm.not",[],[.num n] => return .num (EvmSemantics.UInt256.ofNat n).lnot.toNat
  | "!",[],[.signTest] => return .signTest
  | "evm.iszero",[],[v] => binary "==" v (.num 0)
  | "pack_bytes",[.uint 256],[.raw (.head i)] =>
    if (← get).branchUses then update i fun a => {a with packedWord := true}
    return .packed .other
  | "pack_bytes",[.uint 256],[x] => return .packed (stored x)
  | "cast",[_],[.highPart src k] =>
    revise src fun h => {h with highSlice := max h.highSlice k}
    return .unknown
  | "cast",[.address],[.raw src] => narrow src 160; return .truncated src 160 .low
  | "cast",[.uint w],[.raw src] =>
    if 0 < w && w < 256 && w%8 == 0 then
      narrow src w
      return .truncated src w .low
    return .unknown
  | "slice_zero_padded",[],[xs,p,k] | "slice",[],[xs,p,k] => window xs p k
  -- Forwarding the free-memory cursor can turn a fresh base into
  -- a nonzero displacement of an earlier one. Keep that displacement
  -- on the copy, its length-scaled sentinel and every later load.
  | "overlay",[],[.shared,p,v] => return .edit (edit p v)
  | "abi.packed_store",_,.shared::writes =>
    return if scratch writes then .edit .scratch else .edits (packedEdits writes)
  | "abi.dynamic_size",[],[.raw (.field i 0)] => return .paddedBytes i
  | "buffer.view",[],[_,.num 0] => return .output none
  | "buffer.view",[],[.num p,.num n] =>
    return .output (some (if p+n ≤ 64 then .scratch else .unknown))
  | "buffer.view",[],[p,_] => return .output (some (edit p .unknown))
  | "unpack_bytes",[.uint 256],[v] =>
    if let .cursorSlot := v then return ← cursorRead
    if let .memSlice id off k indexed := v then
      let s ← get
      if let some (i,borrowed) := s.memory.readHeader id off k indexed then
        return .copiedSize i borrowed
      if let some i := s.memory.copiedWord id off k then
        update i fun a => {a with indexed := true}
        return ← indexedRead i k 0
    let id := (← get).fresh
    modify fun s => {s with fresh := id+1}
    return .mem id 0
  | "<",[],[.raw (.head i),.num k] | ">",[],[.raw (.head i),.num k]
  | "<=",[],[.raw (.head i),.num k] | ">=",[],[.raw (.head i),.num k] => comparison op path terms i k true
  | "<",[],[.num k,.raw (.head i)] | ">",[],[.num k,.raw (.head i)]
  | "<=",[],[.num k,.raw (.head i)] | ">=",[],[.num k,.raw (.head i)] => comparison op path terms i k false
  | n,[],[a,b] => binary n a b
  | _,_,_ => return .unknown

/-- A local holding a buffer, a pending edit or a slice captures an
    older image. Only direct reads from the active buffer can consult
    the current copy witnesses. Already loaded scalar values survive. -/
private def captured : Value → Value
  | .shared | .edit .. | .edits .. | .cursorSlot | .memSlice .. => .unknown
  | v => v

/-- The initial decoder scan and the later use scan both see a
    transferred value at its register after the preserved prefix.
    Register zero is the tag. The two scans retain different evidence. -/
private theorem carried_slot {checked reload signBranch tag args jump i v} (kept : List Value)
    (ok : link checked reload signBranch (carried kept (.num tag::args)) = some jump)
    (seen : args[i]? = some v) :
    (bindSlots captured 0 {} (carried kept (.num tag::args)))[kept.length+i+1]? =
      some (captured v) ∧
    jump.environment[kept.length+i+1]? = some (save v).value := by
  have slot : (kept ++ args)[kept.length+i]? = some v := by
    simpa [List.getElem?_append_right (by omega : kept.length ≤ kept.length+i)] using seen
  refine ⟨?_,link_slot ok slot⟩
  rw [← Nat.zero_add (kept.length+i+1)]
  apply slots_at
  exact slot

/-- If dispatch established no parameter identity for the retained
    slots, neither scan can attribute an outgoing head to one of them. -/
private theorem carried_unknown {checked reload signBranch tag args jump i k}
    (ok : link checked reload signBranch
      (carried (List.replicate k .unknown) (.num tag::args)) = some jump)
    (inside : i < k) :
    (bindSlots captured 0 {} (carried (List.replicate k .unknown) (.num tag::args)))[i+1]? =
      some .unknown ∧ jump.environment[i+1]? = some .unknown := by
  have slot : (List.replicate k Value.unknown ++ args)[i]? = some .unknown := by
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_replicate, ite_eq_left inside]
  refine ⟨?_,link_slot ok slot⟩
  rw [← Nat.zero_add (i+1)]
  exact slots_at captured {} 0 (xs := carried (List.replicate k .unknown) (.num tag::args))
    (i := i+1) (v := .unknown) slot

private def assign (env : Env Value) (ns : List (Option Nat)) (vs : List Value) : Env Value :=
  match ns,vs with
  | [some k],[.unknown] | [some k],[] => env.erase k
  | [some k],[v] => env.insert k (captured v)
  | [none],_ | [],_ => env
  | _,_ =>
    let clean := (ns.filterMap id).foldl (·.erase ·) env
    (ns.zip vs).foldl (fun m (k,v) => k.elim m (fun i => m.insert i (captured v))) clean

private def forget (env : Env Value) (e : Expr) : Env Value :=
  if let .assign i _ := bare e then env.erase i else env

/-- Follow aliases through a merge only where both tuples retain the
    exact same source. Do not combine fields discovered on different arms. -/
private def aliases (env : Env Value) : Expr → List Value
  | .meter _ e => aliases env e
  | .seq a e => aliases (forget env a) e
  | .bind false [some i] v e =>
    match bare v with
    | .var j => aliases (assign env [some i] [env[j]?.getD .unknown]) e
    | _ => aliases (env.erase i) e
  | .bind _ ns _ e => aliases (assign env ns []) e
  | .tuple es => es.map fun e =>
    match bare e with
    | .var i => env[i]?.getD .unknown
    | _ => .unknown
  | .var i => [env[i]?.getD .unknown]
  | _ => []

/-- A decoder check can still apply in a later iteration if the
    backedge supplies the very same calldata word. Read sources from
    immutable bindings or literal offsets. Unrelated tuple slots stay
    unknown even if they agree on the first iteration. -/
private def reload (env : Env Value) (e : Expr) : Value :=
  match bare e with
  | .var k => env[k]?.getD .unknown
  | .apply "abi.head" [] [.literal (.uint i)] => .raw (.head i.toNat)
  | .apply "evm.calldataload" [] [.literal (.uint i)] =>
    if i.toNat%32 == 4 then .raw (.head ((i.toNat-4)/32)) else .unknown
  | _ => .unknown

private def reloads (env : Env Value) : Expr → List Value
  | .meter _ e => reloads env e
  | .bind false ns v e => reloads (assign env ns [reload env v]) e
  | .seq _ e => reloads env e
  | .branch _ a b =>
    if ends a then reloads env b else if ends b then reloads env a else
    List.zipWith (fun x y => if x == y then x else .unknown) (reloads env a) (reloads env b)
  | .tuple es => es.map (reload env)
  | e => [reload env e]

mutual
private def noAssignment : Expr → Bool
  | .literal _ | .var _ | .buffer => true
  | .meter _ e | .setBuffer e | .exitLoop e => noAssignment e
  | .bind false _ a b | .seq a b | .andThen a b | .orElse a b => noAssignment a && noAssignment b
  | .branch c a b => noAssignment c && noAssignment a && noAssignment b
  | .apply _ _ es | .tuple es => noAssignments es
  | _ => false
termination_by structural e => e
private def noAssignments : List Expr → Bool
  | [] => true
  | e::es => noAssignment e && noAssignments es
termination_by structural es => es
end

private def stableSlots (temps : Env Value) (env : Env Value) : Expr → Option (Env Value)
  | .meter _ e => stableSlots temps env e
  | .seq (.assign i (.var j)) more => do
    guard (!temps.contains i)
    let same : Bool := match env[i]? with
      | some (.raw (.head h)) => temps[j]? == some (.raw (.head h))
      | _ => false
    stableSlots temps (if same then env else env.erase i) more
  | .nextIter => some env
  | _ => none

/-- Flow.Loop computes the tuple before assigning its slots. Reject
    nested updates, an ambiguous destination and an unrecognized tail.
    A constant cursor is also forgotten when the loop changes it. -/
private def loopAliases (env : Env Value) (body : Expr) : Option (Env Value) := do
  let .bind false ns v tail := bare body | none
  guard (noAssignment v)
  let values := reloads {} v
  guard (ns.length == values.length)
  stableSlots (assign {} ns values) env tail

/-- A changed slot can still explain a numerical operand on the first
    visit. It has to be a raw input at the loop header. Never propagate
    this observation as a stable alias, a width check or a pointer. -/
private def entryWord (before after : Env Value) (n : Nat) : Option Nat := do
  let some (.raw (.head i)) := before[n]? | none
  if after[n]? == some (.raw (.head i)) then none else some i

private theorem entryWord_source {before after : Env Value} {n i : Nat}
    (hit : entryWord before after n = some i) :
    before[n]? = some (.raw (.head i)) := by
  unfold entryWord at hit
  split at hit
  · rename_i w eq
    split at hit <;> simp_all
  · contradiction

private def initialRole (slots : List (Nat × Nat × Path)) (path : Path)
    (role op : String) (arg : Expr) : Scan Unit := do
  let .var n := bare arg | return
  let some (i,origin) := slots.lookup n | return
  let signBranch := (← get).signBranch
  update i fun p =>
    if p.initialUses.any (fun e => e.2.role == role && quotient e.2.operation == quotient op) then p
    else {p with initialUses := (origin,{role,operation := op,path,signBranch}) :: p.initialUses}

/-- Inspect only the assignment-free expression that computes a fresh
    iteration tuple. Drop shadowed slots. A branch may expose arithmetic
    behind its terminating loop test. A later update never reaches here. -/
private def initialOperands (slots : List (Nat × Nat × Path)) (path : Path) :
    Nat → Expr → Scan Unit
  | 0,_ => pure ()
  | fuel+1,e => do
    if slots.isEmpty then return
    match e with
    | .meter _ body => initialOperands slots (0::path) fuel body
    | .bind false ns v body =>
      initialOperands slots (0::path) fuel v
      let live := slots.filter fun p => !ns.contains (some p.1)
      initialOperands live (1::path) fuel body
    | .seq a b =>
      initialOperands slots (0::path) fuel a
      initialOperands slots (1::path) fuel b
    | .branch test left right =>
      initialOperands slots (0::path) fuel test
      if bare left matches .exitLoop _ then initialOperands slots (2::path) fuel right
      if bare right matches .exitLoop _ then initialOperands slots (1::path) fuel left
    | .tuple xs =>
      for x in xs, i in [:xs.length] do initialOperands slots (i::path) fuel x
    | .apply op [] [a,b] =>
      if (op == "/" || op == "%") && (literal? b).any (· > 1) then
        initialRole slots path "unsigned" op a
      else if (op == "+" || op == "-" || op == "*") then
        if (literal? b).any (· > 0) then initialRole slots path "arithmetic" op a
        if (literal? a).any (· > 0) then initialRole slots path "arithmetic" op b
      else if ["<",">","<=",">="].contains op then
        if let .var _ := bare a then
          if let .var _ := bare b then
            initialRole slots path "unsigned" op a
            initialRole slots path "unsigned" op b
    | _ => pure ()

/-- A first-iteration hint carries the actual initializer as well as
    the use. They can be in different scopes after helper extraction. -/
private def initialPaths (path : Path) : Expr → List Path
  | .meter _ value => initialPaths (0::path) value
  | .tuple values => (List.range values.length).map (·::path)
  | _ => [path]

private def initialValue (slots : List (Option Nat × Path)) (env stable : Env Value)
    (path : Path) : Expr → Scan Unit
  | .meter _ body => initialValue slots env stable (0::path) body
  | .bind false _ value _ => do
    let words := slots.filterMap fun (name,origin) => do
      let n ← name
      let i ← entryWord env stable n
      return (n,i,origin)
    if !words.isEmpty && noAssignment value then initialOperands words (0::path) 32 value
  | _ => pure ()

/-- Only the immediately enclosing tuple initializes these slots.
    A statement, call or assignment before the loop cancels the hint. -/
private def initialLoop (slots : List (Option Nat × Path)) (env : Env Value)
    (path : Path) : Expr → Scan Unit
  | .meter _ e => initialLoop slots env (0::path) e
  | .loop _ body =>
    initialValue slots env ((loopAliases env body).getD {}) (0::path) body
  | _ => pure ()

private def single : List Value → Value
  | [v] => v
  | _ => .unknown

/-- Merge only compatible encodings. The outer option distinguishes
    disagreement from two empty observations. -/
private def agree {α : Type} [DecidableEq α] : Option α → Option α → Option (Option α)
  | none,b | b,none => some b
  | some a,some b => if a = b then some (some a) else none

private theorem agree_comm {α : Type} [DecidableEq α] (a b : Option α) : agree a b = agree b a := by
  cases a <;> cases b <;> simp only [agree]
  rename_i a b
  by_cases h : a = b
  · subst b; rfl
  · simp [h,Ne.symm h]

private def Narrow.encodingHint (n : Narrow) : Option (Nat × Encoding) :=
  if n.boolHint then some (1,.low) else n.bits.map (·,n.encoding)

/-- Join the observed uses of one array element width. Do not let the
    first arm decide the type, or manufacture a mask from padding checks. -/
private def combine (n m : Narrow) : Narrow :=
  if n.conflict || m.conflict then {conflict := true} else
  let base : Narrow := {
    arithmetic := n.arithmetic || m.arithmetic, highSlice := max n.highSlice m.highSlice,
    checkedWidth := n.checkedWidth || m.checkedWidth}
  match agree n.encodingHint m.encodingHint with
  | none => {conflict := true}
  | some none => {base with boolean := n.boolean || m.boolean}
  | some (some (1,_)) => {base with boolean := true}
  | some (some (w,encoding)) => {base with
      bits := some w,encoding,
      paddingOnly := (n.bits.isNone || n.paddingOnly) && (m.bits.isNone || m.paddingOnly)}

private theorem combine_comm (a b : Narrow) : combine a b = combine b a := by
  simp only [combine,agree_comm a.encodingHint b.encodingHint,Bool.or_comm a.conflict b.conflict,
    Bool.or_comm a.arithmetic b.arithmetic,Nat.max_comm a.highSlice b.highSlice,
    Bool.or_comm a.checkedWidth b.checkedWidth,Bool.or_comm a.boolean b.boolean,
    Bool.and_comm (a.bits.isNone || a.paddingOnly) (b.bits.isNone || b.paddingOnly)]

/-- A constant index (including the first loop iteration) becomes a
    fixed field relative to the length word. A symbolic index contributes
    to the element summary directly. Never let the length itself vote. -/
private def itemHint (a : Param) : Narrow :=
  a.fields.foldl (fun n f => if f.offset ≥ 32 then combine n f.hint else n) a.item

/-- Join observations about a length read already present at the fork.
    A single arm can supply a matching copy or bound. Neither arm borrows
    the other's stride, and neither exports its aliases, memory or fields. -/
private def arrayUses (p a b : Param) : Param := Id.run do
  if p.conflict || p.fields.isEmpty then return p
  if a.conflict || b.conflict then return p
  let some (some stride) := agree a.stride b.stride | return p
  if stride != 1 && stride != 32 then return p
  if p.stride.any (· != stride) then return p
  if p.stride.isNone && p.fields.length != 1 then return p
  let some len := p.lengthRead | return p
  let same := fun q : Param => q.lengthRead.any (·.path == len.path)
  if !(same a && same b) then return p
  let base := {p with
    stride := some stride, bounds := a.bounds || b.bounds, copied := a.copied || b.copied}
  if !(base.bounds || base.copied) then return p
  if stride == 1 then return base
  let supported := fun q : Param => q.stride == some stride && (q.bounds || q.copied)
  let hint := fun q => if supported q then itemHint q else p.item
  let indexed := fun q => supported q && (q.indexed || q.fields.any (·.offset ≥ 32))
  return {base with item := combine (hint a) (hint b),indexed := indexed a || indexed b}

private theorem arrayUses_comm (p a b : Param) : arrayUses p a b = arrayUses p b a := by
  simp only [arrayUses,agree_comm,Bool.or_comm,Bool.and_comm,combine_comm]

/-- A terminating arm can observe the element type of an array
    copied before the branch. Transfer only this observation. Do not
    export its writes, new fields, variable bindings or memory names. -/
private def elementUses (before after : Facts) : Facts :=
  {before with params := before.params.map fun i p =>
    match after.params[i]? with
    | some q =>
      if p.copied && p.stride.isSome && q.stride == p.stride && !q.conflict && q.indexed then
        {p with item := q.item, indexed := true}
      else p
    | none => p}

/-- Keep the operand uses and possible small comparisons. An arithmetic
    observation is interpreted at publication, independently of any
    declarations inferred by examining just one arm. -/
private def retainUses (p q : Param) : Param :=
  {p with
    -- A second extraction can invalidate a width seen before the
    -- branch. Do not import a branch-local positive width constraint.
    hint := {p.hint with highSlice := max p.hint.highSlice q.hint.highSlice}
    uses := q.uses, initialUses := q.initialUses, smallComparison := p.smallComparison <|> q.smallComparison,
    limitConflict := p.limitConflict || q.limitConflict,
    packedWord := p.packedWord || q.packedWord,
    nonzeroUse := p.nonzeroUse || q.nonzeroUse}

/-- A delayed head may already have been inventoried by armHeads.
    Record direct operand uses only for that exact occurrence in that
    same arm. Never make another load of the same offset into an alias
    of this one, or export a branch-local pointer or type constraint. -/
private def conditionalUses (before after : Facts) : Facts := Id.run do
  if before.conditional.isEmpty then return before
  if !before.branchUses then return before
  let conditional := before.conditional.map fun i p =>
    match after.params[i]? <|> after.conditional[i]? with
    | some q =>
      if q.path != p.path || q.conflict || q.hint.conflict then p
      else if q.lengthRead.isSome && q.stride.isSome && (q.copied || q.bounds) then
        {q with conditional := true}
      else if q.fields.isEmpty && q.hint.bits.isNone && !q.hint.boolean && q.bound.isNone then
        retainUses p q
      else p
    | _ => p
  return {before with conditional}

private def localUses (before after : Facts) (left : Option Facts := none) : Facts :=
  {conditionalUses before after with params := before.params.map fun i p =>
    match after.params[i]? with
    | some q =>
      let current := retainUses p q
      if p.fields.isEmpty then current else
      match left.bind (·.params[i]?) with
      | some other => arrayUses current other q
      | none => current
    | none => p}

/-- An alternative can supply a use of a transferred word. Carry the
    evidence for that source only, discarding all arm-local bindings and
    memory updates. For arrays, require the very same identified stride. -/
private def transferredUses (before after : Facts) : Facts :=
  {conditionalUses before after with params := before.params.map fun i p =>
    match after.params[i]? with
    | none => p
    | some q =>
      let base := retainUses p q
      if p.stride.isSome && q.stride == p.stride && !q.conflict then
        {base with item := q.item, indexed := q.indexed, fields := q.fields, elementFields := q.elementFields}
      else base}

/- A compiler may delay a literal head load until a single arm of
    a conditional (including an expression producing a tuple). Record
    this exact occurrence, without propagating aliases, casts, stores
    or bounds from one arm into another. A main-path read wins even
    when discovered later. -/
mutual
private def armHeads (p : Path) (target : Option Nat) (e : Expr) : Scan Unit := do
  match e with
  | .meter _ body => armHeads (0::p) target body
  | .bind _ ns v body =>
    let name := match ns with | [n] => n | _ => none
    armHeads (0::p) name v
    armHeads (1::p) target body
  | .branch c yes no =>
    armHeads (0::p) none c
    armHeads (1::p) none yes
    armHeads (2::p) none no
  | .seq a b | .andThen a b | .orElse a b | .whileDo a b | .forIn _ a b | .builder _ a b =>
    armHeads (0::p) none a
    armHeads (1::p) none b
  | .loop _ body | .setBuffer body | .exitLoop body | .assign _ body =>
    armHeads (0::p) none body
  | .apply op [] [pos] =>
    if let some n := literal? pos then
      let off := if op == "abi.head" then 4 + n*32 else n
      if (op == "abi.head" || op == "evm.calldataload") && off%32 == 4 && off < 2^53 then
        let word := (off-4)/32
        let read : Param := {word, name := target, path := p, conditional := true}
        modify fun s => {s with conditional := s.conditional.insertIfNew word read}
    else armHeads (0::p) none pos
  | .tuple args | .apply _ _ args | .invoke _ args => armArgs p 0 args
  | .literal _ | .var _ | .buffer | .nextIter => pure ()
termination_by structural e

private def armArgs (p : Path) (i : Nat) (es : List Expr) : Scan Unit := do
  match es with
  | [] => pure ()
  | e::rest =>
    armHeads (i::p) none e
    armArgs p (i+1) rest
termination_by structural es
end

private def extendFields (known candidates : List FieldRead) : List FieldRead :=
  known ++ candidates.filter (fun f => !known.any (·.offset == f.offset))

/-- The index scan always retains the existing occurrence at a known
    byte offset, including its original path in the decoder. -/
private theorem extendFields_keeps {known : List FieldRead} (extra : List FieldRead)
    {field : FieldRead} (found : field ∈ known) : field ∈ extendFields known extra :=
  List.mem_append_left _ found

private def addFirstFields (p arr : Param) : Param :=
  if p.stride.isSome && p.stride == arr.stride && !p.conflict && !arr.conflict &&
      (arr.indexed || arr.fields.any (·.offset ≥ 32)) &&
      p.lengthRead.map (·.path) == arr.lengthRead.map (·.path) then
    {p with
      fields := extendFields p.fields arr.fields, indexed := true,
      item := combine p.item arr.item,
      elementFields := extendFields p.elementFields arr.elementFields}
  else p

private theorem addFirstFields_uses (p arr : Param) : (addFirstFields p arr).uses = p.uses := by
  unfold addFirstFields
  split <;> rfl

/-- A concrete first iteration can identify record offsets after
    the widened scan has forgotten a changing index. Keep its fields
    only on the same array. All operand uses must have stable sources. -/
private def firstFields (base initial : Facts) : Facts :=
  {base with params := base.params.map fun i p =>
    match initial.params[i]? with
    | some arr => addFirstFields p arr
    | none => p}

private def handoffLink (values : List Value) : Scan Unit := do
  let s ← get
  if let some jump := link s.checked (s.branchUses && !s.params.isEmpty) s.signBranch
      (carried s.preserved values) then
    set {s with links := Link.arrive s.incoming jump::s.links}

private def guardEvidence (condition : Expr) (cond : Value) (yes no : Expr) : Scan Unit := do
  if let .boundary i holds := cond then
    if aborts (if holds then no else yes) && !aborts (if holds then yes else no) then
      modify fun s => {s with memory := s.memory.cap i}
  if let .compared i check := cond then
    -- A surviving branch can test exactly the zero boundary. The
    -- result of a numerical flag conversion is weaker evidence.
    if check.test.isolatesZero && (← get).branchUses then
      if let .apply actual [] terms := bare condition then
        if actual == check.op then
          if let some (.literal (.uint _)) := terms[if check.first then 1 else 0]? then
            role check.op check.path "zero" true (.raw (.head i))
    let failure := if check.test.below then no else yes
    let success := if check.test.below then yes else no
    if aborts failure && !aborts success then
      update i fun a =>
        if a.bound.any (·.test.exclusive ≤ check.test.exclusive) then a
        else {a with bound := some check}
    else if aborts success && !aborts failure then
      -- Continuing only above the limit does not check that the product fits.
      update i fun a =>
        if a.smallComparison.any (·.test.exclusive == check.test.exclusive) then
          {a with limitConflict := true}
        else a

/-- Only the selected equality arm inherits this check. An empty
    rejection can compete with a diagnostic revert on either side.
    Neither the rejected arm nor its uses get the other side's fact. -/
private def widthEvidence (cond : Value) (taken : Bool) (success failure : Expr) : Scan Unit := do
  if let .sameBits src width code equal padding := cond then
    unless taken == equal do return
    if padding then
      unless aborts failure && !aborts success do return
    else unless aborts failure do
      let .literal .unit := bare success | return
      unless ends failure do return
    -- A loop may exit before its first backedge check.
    if (← get).inLoop && (src matches .head _) then return
    validated src width code padding
    if let .head i := src then
      if code == .low then
        modify fun s => {s with checked := s.checked.insert (i,width)}

private def inventory (p : Path) (e : Expr) : Scan Unit := do
  unless (← get).inventoried do armHeads p none e

private def enterArm (path : Path) (cond : Value) (s : Facts) : Facts :=
  {s with inventoried := true,scope := path,signBranch := s.signBranch || cond == .signTest}

/-- The other arm of a one-sided statement can still consume a parameter.
    Keep its observed uses but no aliases, stores or bounds at the join. -/
private def optionalArm (path : Path) (e : Expr) (cond : Value) (act : Scan (List Value)) :
    Scan Unit := do
  inventory path e
  let s ← get
  if aborts e then return
  if !s.branchUses || (s.params.isEmpty && s.conditional.isEmpty) then
    if !ends e && !untouched e then set (resetMemory s)
    return
  set (enterArm path cond s)
  let _ ← act
  modify fun after =>
    {localUses s after (some s) with
      memory := if ends e then s.memory else s.memory.join s.memory after.memory}

mutual
private def scan (env : Env Value) (path : Path) (target : Option Nat) (e : Expr)
    (handoff := false) (charged := false) : Scan (List Value) := do
  match e with
  | .meter fees body =>
    let masks := (← get).masks
    unless masks.isEmpty do
      for (id,w) in masks.getD path [] do
        if let some (.raw src) := env[id]? then
          -- A wider redundant mask adds no constraint to a value
          -- already checked against the same or a narrower width.
          revise src fun n =>
            if n.checkedWidth && n.bits.any (· ≤ w) then n else n.note w
    let paid := (← get).memory.checkCharges && chargedCopy fees body
    scan env (0::path) target body handoff paid
  | .literal v =>
    let result := [(v.numeric.map (Value.num ∘ EvmSemantics.UInt256.toNat)).getD .unknown]
    if handoff then handoffLink result
    return result
  | .var i => return [env[i]?.getD .unknown]
  | .buffer => return [.shared]
  | .tuple vs =>
    let values ← arguments env path 0 vs
    if handoff then handoffLink values
    return values
  | .bind writable ns v body =>
    let name := match ns with | [n] => n | _ => none
    let vs ← scan env (0::path) name v
    if let (some id,[.base i 0]) := (name,vs) then
      update i fun a => {a with base := a.base <|> some id}
    let next := assign env ns vs
    if !writable then return ← scan next (1::path) target body handoff
    let prior ← get
    let outer := prior.writable
    let slots := ns.filterMap id
    modify fun s => {s with writable := slots ++ outer}
    let out ← scan next (1::path) target body handoff
    modify fun s => {s with writable := outer}
    if !prior.inLoop && prior.branchUses &&
        slots.any (fun n => next[n]? matches some (.raw (.head _))) then
      let positions := initialPaths (0::path) v
      if ns.length == positions.length then initialLoop (ns.zip positions) next (1::path) body
    return out
  | .seq first body =>
    let _ ← scan env (0::path) none first
    scan (forget env first) (1::path) target body handoff
  | .andThen c rhs | .orElse c rhs =>
    let cond := single (← scan env (0::path) none c)
    match e with
    | .andThen .. => guardEvidence c cond rhs (.literal (.boolean false))
    | _ => guardEvidence c cond (.literal (.boolean true)) rhs
    optionalArm (1::path) rhs cond (scan env (1::path) none rhs)
    match e with
    | .andThen .. => widthEvidence cond false (.literal (.boolean false)) rhs
    | _ => widthEvidence cond true (.literal (.boolean true)) rhs
    return []
  | .branch c yes no =>
    let cond := single (← scan env (0::path) none c)
    -- IndexCases.test compares a saved label against a literal. Visit
    -- its selected arm at the original path, including literal handoffs.
    if let .decided taken := cond then
      if (← get).redirected then
        if taken then return ← scan env (1::path) target yes handoff
        else return ← scan env (2::path) target no handoff
    guardEvidence c cond yes no
    if literal? yes == some 1 && literal? no == some 0 then return [cond]
    if let .literal .unit := bare yes then
      optionalArm (2::path) no cond (scan env (2::path) none no)
      widthEvidence cond true yes no
      return []
    if let .literal .unit := bare no then
      optionalArm (1::path) yes cond (scan env (1::path) none yes)
      widthEvidence cond false no yes
      return []
    if let .exitLoop _ := bare yes then
      inventory (1::path) yes
      return ← scan env (2::path) target no handoff
    if let .exitLoop _ := bare no then
      inventory (2::path) no
      return ← scan env (1::path) target yes handoff
    -- A decoder may consist of a cascade of successful blocks with a
    -- REVERT at each alternative. Only one arm can supply later values.
    -- Retain the conditional nature and exact position of its reads.
    let left := rejection yes
    let right := rejection no
    if left != right then
      let outer := (← get).guarded
      modify fun s => {s with guarded := true}
      let result ← if left > right then do
          inventory (1::path) yes
          if (← get).memory.hasCopies then
            let old ← get
            let _ ← scan env (1::path) none yes
            modify (elementUses old)
          widthEvidence cond false no yes
          scan env (2::path) target no handoff
        else do
          inventory (2::path) no
          if (← get).memory.hasCopies then
            let old ← get
            let _ ← scan env (2::path) none no
            modify (elementUses old)
          widthEvidence cond true yes no
          scan env (1::path) target yes handoff
      modify fun s => {s with guarded := outer}
      return if left > 0 && right > 0 then [] else result
    unless (← get).inventoried do
      armHeads (1::path) none yes
      armHeads (2::path) none no
    -- The entire subtree has already been visited by armHeads. Nested
    -- splits need only the use scan. The join restores both flags.
    let enter := fun arm => enterArm (arm::path) cond
    if handoff || (← get).redirected then
      let old ← get
      modify (enter 1)
      let _ ← scan env (1::path) none yes handoff
      let leftMemory := (← get).memory
      modify fun after => {transferredUses old after with links := after.links}
      let other ← get
      modify (enter 2)
      let _ ← scan env (2::path) none no handoff
      modify fun after => {transferredUses other after with
        links := after.links, memory := old.memory.join leftMemory after.memory}
    else
      -- Only publication asks for additional, branch-local uses.
      -- Never reinterpret these as constraints at the join.
      let old ← get
      let inspect := old.branchUses && (!old.params.isEmpty || !old.conditional.isEmpty)
      if inspect then
        modify (enter 1)
        let _ ← scan env (1::path) none yes
        let leftFacts ← get
        let other := localUses old leftFacts
        set (enter 2 other)
        let _ ← scan env (2::path) none no
        modify fun after => {localUses other after (some leftFacts) with
          memory := old.memory.join leftFacts.memory after.memory}
      else if old.memory.hasCopies then
        if ends yes then
          modify (enter 1)
          let _ ← scan env (1::path) none yes
          modify (elementUses old)
        if ends no then
          let other ← get
          modify (enter 2)
          let _ ← scan env (2::path) none no
          modify (elementUses other)
        modify resetMemory
      else if old.memory.positioned && !untouched e then modify resetMemory
    let a := aliases env yes
    let b := aliases env no
    return List.zipWith (fun x y => if x == y then x else .unknown) a b
  | .loop _ body =>
    -- Forget changing registers before attributing operands. A concrete
    -- initial cursor may still supply field offsets on the same array.
    let prior ← get
    let before := prior.memory
    let start := {prior with inLoop := true}
    let rebind := prior.writable.any env.contains
    let stable := if rebind then (loopAliases env body).getD (prior.writable.foldl (·.erase ·) env)
                  else env
    set start
    let _ ← scan stable (0::path) none body
    if rebind && !prior.inLoop && prior.params.toList.any (fun (_,p) => p.lengthRead.isSome) then
      let base ← get
      set {start with checked := []}
      let _ ← scan env (0::path) none body
      modify (firstFields base)
    modify fun s => {s with checked := prior.checked, inLoop := prior.inLoop}
    if before.positioned && preservesArrays [] body then
      modify fun s => {s with memory := before.afterLoop}
    else modify resetMemory
    return []
  | .setBuffer v =>
    let val := single (← scan env (0::path) none v)
    -- An unknown address can denote the very same bytes, including
    -- scratch writes at constant offsets and one-byte writes.
    modify fun s => install s v val charged
    return []
  | .apply op fs args =>
    let vs ← arguments env path 0 args
    let value ← operation op fs args vs target path
    if outputView op then
      -- A call can return fewer bytes than requested. A zero-size
      -- view cannot overwrite any byte. Otherwise account for a
      -- possible write beginning at the actual output address.
      match vs.getLast? with
      | some (.output none) => pure ()
      | some (.output (some change)) => modify fun s => {s with memory := s.memory.apply change}
      | _ => modify resetMemory
    return [value]
  | _ => return []
termination_by structural e

private def arguments (env : Env Value) (p : Path) (i : Nat) (es : List Expr) :
    Scan (List Value) := do
  match es with
  | [] => return []
  | e::rest =>
    let v := single (← scan env (i::p) none e)
    return v :: (← arguments env p (i+1) rest)
termination_by structural es
end

private def fieldCandidate (f : FieldRead) : String :=
  if f.hint.conflict then "unknown"
  else match f.nested with
    | none => f.hint.candidate
    | some 1 => "bytes"
    | some _ => "unknown[]"

private abbrev Locations := Std.HashMap Path (Span × Span)

private def range (whereAt : Span × Span) : List (String × Lean.Json) :=
  [("start", Lean.toJson whereAt.1.first), ("end", Lean.toJson whereAt.1.past),
   ("readingStart", Lean.toJson whereAt.2.first), ("readingEnd", Lean.toJson whereAt.2.past)]

/-- Some nodes, including unit arms, need no printed text. Link only
    occurrences that have a nonempty interval in both projections. -/
private def visibleRange (loc : Resolve) (path : Path) : List (String × Lean.Json) :=
  (visibleSpans loc path).elim [] range

/-- A field may be inlined. Its local number alone cannot identify
    the exact load in both views. -/
private def fieldsJson (loc : Resolve) (fs : List FieldRead) : Lean.Json := Lean.toJson <|
  (fs.mergeSort (·.offset ≤ ·.offset)).map fun f =>
    Lean.Json.mkObj (visibleRange loc f.path ++ [("offset", Lean.toJson f.offset), ("local", Lean.toJson f.name),
      ("candidate", Lean.toJson (fieldCandidate f)),
      ("bits", if f.hint.conflict then .null else Lean.toJson f.hint.bits)])

private structure Classification where
  kind : String
  candidate : String
  hint : Narrow
  fields : List FieldRead
  indexed : List FieldRead
  isArray : Bool

private def classify (a : Param) : Classification :=
  let isArray := a.lengthRead.isSome && a.stride.isSome && !a.conflict
  let isTuple := !isArray && !a.conflict && !a.lengthUse && a.fields.length ≥ 2
  let kind := if isArray then (if a.stride == some 1 then "bytes" else "array")
    else if isTuple then "tuple" else if a.fields.isEmpty then "word" else "unknown"
  let hint := if isArray && a.stride == some 32 then
      itemHint a
    else if kind == "word" then a.hint else {}
  -- Extracting another field above an unvalidated low mask suggests
  -- packed data. The mask is real but insufficient to infer the width.
  let hint := if !hint.checkedWidth && hint.encoding == .low &&
      hint.bits.any (· ≤ hint.highSlice) then {hint with conflict := true} else hint
  let candidate := match kind with
    | "word" => hint.candidate
    | "array" => hint.candidate ++ "[]"
    | _ => kind
  -- Fixed reads inside a byte payload or multiword element are still
  -- useful evidence. Keep the actual offsets from the length word.
  -- Offset zero is the length itself, never a member of the payload.
  let fields := if isTuple then a.fields
    else if isArray && a.stride != some 32 then a.fields.filter (·.offset ≥ 32)
    else []
  -- Require an independent length/stride check for symbolic fields.
  -- A scale used to compute an address alone cannot establish a record.
  let indexed := if isArray && a.stride.any (· > 32) && (a.bounds || a.copied)
    then a.elementFields else []
  ⟨kind,candidate,hint,fields,indexed,isArray⟩

private def scaleWitness (check : CheckedBound) (u : Use) : Bool :=
  u.factor.any fun (k,scope) => scope == check.scope && productLimit check.test.exclusive k

/-- An overflow comparison has its own position. If it vanished, an
    ordinary unsigned link may still be shown, but cannot discharge the
    exact comparison-path requirement in inferredWord. -/
private def Anchor.forCheck (u : Anchor) (check : CheckedBound) (resolve : Option Resolve) : Anchor :=
  let test : Use := {u.toUse with operation := check.op, path := check.path, signBranch := check.signBranch}
  match resolve with
  | none => ⟨test,.pending⟩
  | some loc => ⟨test,.resolved (test.locate loc <|> u.locate loc)⟩

/-- A materialized nonzero flag can be part of an overflow check.
    Keep the flag evidence without mistaking it for a validated width. -/
private def observed (a : Param) (resolve : Option Resolve := none) : Param :=
  -- Publish the actual limit comparison when it corroborates a
  -- constant product. An unrelated comparison cannot stand in for it.
  let a := match a.smallComparison with
    | some check =>
      if !a.limitConflict && a.bound.isNone &&
          a.uses.any (fun u => scaleWitness check u.toUse) then
        {a with uses := a.uses.map fun u =>
          if u.role == "unsigned" then u.forCheck check resolve else u}
      else a
    | none => a
  let numeric := a.uses.any (fun u => u.role == "arithmetic" ||
    u.operation == "/" || u.operation == "%" || u.operation == "evm.sdiv" || u.operation == "evm.smod")
  -- A flag derived from the input is distinct from storing or keying by
  -- the unconverted word. Preserve both observations. A checked Boolean
  -- encoding still takes precedence over later uses of the original word.
  let flagOnly := !numeric && a.hint.boolHint && !a.hint.checkedWidth &&
    (a.uses.any (fun u => u.role == "stored" || u.role == "mappingKey") ||
     a.smallComparison.any (·.test.exclusive > 2))
  if flagOnly then {a with hint := {a.hint with flagOnly := true}} else
  -- A bare comparison with zero carries no numeric type on its own.
  -- Keep the link when another use of the original word is visible.
  let a := if !a.nonzeroUse && !a.hint.boolean &&
      a.uses.any (fun u => u.role == "signed" || u.role == "value" || u.role == "stored" ||
      u.role == "arithmetic" || u.role == "modular" || u.role == "mappingKey" ||
      quotient u.operation) then a
    else {a with uses := a.uses.filter (·.role != "zero")}
  if !numeric then a else
    -- A nonzero flag observed only after a split is evidence of a
    -- use, never an ABI width check on the other successors.
    let flag := a.nonzeroUse && !a.hint.checkedWidth && a.hint.bits.isNone
    {a with hint := {a.hint with arithmetic := true,boolean := a.hint.boolean || flag}}

/-- Both sites must use the original word. A key or a storage value
    by itself may be opaque. An order comparison on a key alone cannot
    distinguish a numeric index from an ordered byte string. -/
private def supportsUnsigned (u v : Use) : Bool :=
  u.path != v.path && (v.role != "zero" || v.comparesZero) && match u.role,v.role with
    | "unsigned","arithmetic" | "unsigned","value" | "unsigned","stored"
    | "modular","arithmetic" | "value","arithmetic" | "value","zero" => true
    | "unsigned","mappingKey" | "unsigned","zero" => quotient u.operation
    | _,_ => false

/-- Retain the complete set of conflicts even when a particular use
    no longer has a location. By-use estimates never establish a width
    or override an encoding. A signed order test against zero needs a
    separate zero check and no arithmetic or competing role. -/
private def inferredWord (a : Param) (uses : List Use) : Option String := do
  guard (!a.conflict && !a.hint.conflict && !a.hint.checkedWidth && !a.hint.boolHint &&
    !a.hint.flagOnly && a.hint.bits.isNone && a.bound.isNone && !a.limitConflict)
  if let some check := a.smallComparison then
    guard (uses.any (scaleWitness check))
    guard (uses.any fun u => u.role == "unsigned" && u.path == check.path)
  guard (!a.uses.any fun u => u.role == "account" || u.role == "slot")
  if a.uses.any (·.role == "signed") then
    guard (a.uses.all fun u => u.role == "signed" || u.role == "zero")
    guard (uses.any fun u => u.role == "signed" && u.comparesZero &&
      uses.any fun v => v.role == "zero" && v.comparesZero && v.equality && u.path != v.path)
    return "int256"
  -- If the argument also escapes verbatim in a byte string, unsigned
  -- arithmetic seen only inside a sign split may be an interpretation
  -- of an opaque word or a signed magnitude. Keep all operand links.
  guard (uses.any fun u => uses.any fun v =>
    (!a.packedWord || !u.signBranch || !v.signBranch) && supportsUnsigned u v)
  return "uint256"

/-- Supplement an existing operand with at most one use from the first
    iteration. A second site must support the hint in both projections. -/
private def corroborates (first other : LocatedUse) : Bool :=
  let apart := fun (s t : Span) => s.first != t.first || s.past != t.past
  apart first.2.1 other.2.1 && apart first.2.2 other.2.2 &&
    (supportsUnsigned first.1 other.1 || supportsUnsigned other.1 first.1)

private def supplemental (a : Param) (loc : Resolve) (found : List LocatedUse) :
    Option ((Span × Span) × LocatedUse) :=
  a.initialUses.findSome? fun (path,u) => do
    let origin ← visibleSpans loc path
    let site ← u.locate loc
    if found.any (corroborates site) && inferredWord a (u :: found.map Prod.fst) == some "uint256"
      then some (origin,site)
      else none

private theorem supplemental_supported {a : Param} {loc : Resolve} {found : List LocatedUse}
    {origin : Span × Span} {site : LocatedUse} (hit : supplemental a loc found = some (origin,site)) :
    (∃ path, (path,site.1) ∈ a.initialUses ∧ visibleSpans loc path = some origin) ∧
    site.1.locate loc = some site ∧ ∃ other ∈ found, corroborates site other = true := by
  obtain ⟨⟨p,u⟩,mem,ok⟩ := List.exists_of_findSome?_eq_some hit
  change (visibleSpans loc p).bind (fun init => (u.locate loc).bind (fun s =>
    if found.any (corroborates s) && inferredWord a (u :: found.map Prod.fst) == some "uint256"
      then some (init,s) else none)) = _ at ok
  obtain ⟨init,source,read⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨v,x,y⟩,whereAt,h⟩ := Option.bind_eq_some_iff.mp read
  split at h
  · rename_i cond
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have same := (Use.locate_iff _ _ _ _ _).mp whereAt
    rw [same.1] at mem whereAt
    simp only [Bool.and_eq_true] at cond
    exact ⟨⟨p,mem,source⟩,whereAt,List.any_eq_true.mp cond.1⟩
  · contradiction

private def orderTest : String → Bool
  | "<" | ">" | "<=" | ">=" => true
  | _ => false

/-- Contraction can change a displacement's sign. Moving a field read
    into a test can put it on the left and reverse the comparison.
    Keep the original evidence and coordinates. Only take the spelling
    of the operation from the corresponding final syntax node. -/
private def displayOp (finalOp : Span → Option String) (u : Use) (site : Span × Span) :
    String := Id.run do
  if u.operation == "+" || u.operation == "-" then
    if let some op := finalOp site.1 then
      if op == "+" || op == "-" then return op
  else if orderTest u.operation then
    if let some op := finalOp site.1 then
      if orderTest op then return op
  else if u.operation == "==" || u.operation == "!=" then
    if let some op := finalOp site.1 then
      if op == "==" || op == "!=" then return op
  return u.operation

private def describe (loc : Resolve) (finalOp : Span → Option String) (a : Param) : Option Lean.Json := do
  let spans ← loc a.path
  let ⟨kind,candidate,hint,fields,indexed,isArray⟩ := classify a
  let extra := if indexed.isEmpty then [] else [("elementFields", fieldsJson loc indexed)]
  let lengthSite := if isArray then a.lengthRead.toList.flatMap (fun f => visibleRange loc f.path) else []
  let extra := if lengthSite.isEmpty then extra else ("lengthRead",Lean.Json.mkObj lengthSite)::extra
  let extra := match a.bound with
    | some bound => Id.run do
      let some site := visibleSpans loc bound.path | return extra
      let shown := (finalOp site.1).getD bound.op
      let some result := bound.test.displayed? shown bound.first bound.constant | return extra
      return ("upperBound",Lean.Json.mkObj (range site ++ [
        ("operation",Lean.toJson shown), ("wordFirst",Lean.toJson bound.first),
        ("exclusive",Lean.toJson (toString bound.test.exclusive)),
        ("below",Lean.toJson result.val)]))::extra
    | none => extra
  let located := a.uses.reverse.filterMap (·.locate loc)
  let word := kind == "word" && candidate == "unknown"
  let hintFromUse := if word then inferredWord a (located.map Prod.fst) else none
  let first := if word && hintFromUse.isNone then supplemental a loc located else none
  let numeric := hintFromUse <|> first.map (fun _ => "uint256")
  let byUse := numeric.isSome
  let candidate := numeric.getD candidate
  let link := fun (entry : List (String × Lean.Json)) (use : LocatedUse) =>
    let (u,site) := use
    Lean.Json.mkObj (range site ++ entry ++
      [("role",Lean.toJson u.role), ("operation",Lean.toJson (displayOp finalOp u site))])
  let uses := located.map (link [])
  let uses := match first with
    | some (origin,site) => uses ++ [link [("loopInput",Lean.Json.mkObj (range origin))] site]
    | none => uses
  let extra := if uses.isEmpty then extra else ("uses",Lean.toJson uses)::extra
  let extra := match a.ifLengthsFit64 with
    | none => extra
    | some (words,alternative) =>
      ("ifLengthsFit64",Lean.Json.mkObj [
        ("words",Lean.toJson words),("candidate",Lean.toJson alternative)]) :: extra
  let evidence := [("head",true),("conditional",a.conditional),("byUse",byUse),("base",!a.fields.isEmpty),
    ("length",isArray),("bounds",a.bounds),("copy",a.copied),("paidCopy",a.paidCopy),
    ("index",a.indexed || (isArray && a.fields.any (·.offset ≥ 32))),
    ("fields",!fields.isEmpty || !indexed.isEmpty),
    ("mask",hint.bits.isSome && hint.encoding == .low && !hint.paddingOnly),
    ("signextend",hint.bits.isSome && hint.encoding == .signed),
    ("leftAligned",hint.bits.isSome && hint.encoding == .left),("boolean",hint.boolHint),
    ("nonzero",hint.boolean && !hint.boolHint),("arithmetic",hint.boolean && hint.arithmetic),
    ("validated",hint.checkedWidth && !hint.conflict),("conflict",hint.conflict || a.conflict)]
  return Lean.Json.mkObj (range spans ++ extra ++ [
    ("word", Lean.toJson a.word), ("offset", Lean.toJson (4+32*a.word)),
    ("local", Lean.toJson a.name), ("kind", Lean.toJson kind),
    ("candidate", Lean.toJson candidate), ("bits", if hint.conflict then .null else Lean.toJson hint.bits),
    ("base", if a.fields.isEmpty then .null else Lean.toJson a.base),
    ("length", if isArray then Lean.toJson (a.lengthRead.bind (·.name)) else .null),
    ("stride", if isArray then Lean.toJson a.stride else .null),
    ("fields", fieldsJson loc fields),
    ("evidence", Lean.toJson ((evidence.filter Prod.snd).map Prod.fst))])

private structure FunctionLayout where
  selector : Nat
  path : Path
  arm : Path
  shared : Bool
  params : List Param

structure RegionPath where
  tag : Nat
  kept : Option Nat
  reversePath : Path

private structure Continuation where
  term : Expr
  path : Path
  kept : Option Nat

private abbrev Menu := Std.HashMap Nat Continuation

/-- Associate the checked menu's actual tags with the corresponding
    arm bodies. Skip only the prefix assignment introduced by that arm.
    Paths stay in the syntax of the same emitted program. -/
private def menu (e : Expr) (routes : List RegionPath) : Menu := Id.run do
  if routes.isEmpty then return {}
  let .bind true names _ (.loop [] (.seq (.meter _ choices) .nextIter)) := e | return {}
  let slots := names.length
  let mut result : Menu := {}
  for ⟨tag,kept,path⟩ in routes do
    if kept.any (· ≥ slots) then return {}
    let mut term := choices
    for i in path.reverse do
      let .branch _ yes no := term | return {}
      term := if i == 1 then yes else no
    let mut here := path ++ [0,0,0,1,0]
    if kept.isSome then
      match term with
      | .bind false _ source _ | .assign 0 source => term := source
      | _ => return {}
      here := 0::here
    result := result.insert tag ⟨term,here,kept⟩
  return result

namespace MemoryDispatch

open SelectorWord (Header)

private structure Transfer where
  tag : Nat
  args : List Route
  header : Header

private abbrev Step := List Entry × Option Transfer

private def word? (env : Env Route) (rhs : Expr) : Option (Nat × Bool) := do
  let .apply "overlay" [] [.buffer, off, value] := bare rhs | none
  let .apply "pack_bytes" [.uint 256] [v] := bare value | none
  return (← literal? off, route env [] v matches .firstWord)

/-- An untracked store invalidates future loads. An immutable selector
    captured before it can still be passed to another menu entry. -/
private def update (env : Env Route) (header : Header) (rhs : Expr) : Option Header := do
  guard (untouched rhs)
  let some (p, first) := word? env rhs | return ← SelectorWord.forget header
  SelectorWord.store header p first

private def load (header : Header) (rhs : Expr) : Bool := Id.run do
  if header != .inMemory then return false
  let .apply "unpack_bytes" [.uint 256] [v] := bare rhs | return false
  let .apply "slice_zero_padded" [] [.buffer, off, len] := bare v | return false
  return literal? off == some 0 && literal? len == some 32

private def transfer (env : Env Route) (header : Header) (e : Expr) : Option Transfer := do
  let xs := match e with | .tuple xs => xs | _ => [e]
  let tag::args := xs | none
  let id ← literal? tag
  guard (args.all untouched)
  let values := args.map fun a =>
    match route env [] a with
    | .selector => Route.selector
    | .firstWord => .firstWord
    | _ => .other
  return ⟨id, values, header⟩

/-- Record the matched branch and continue along the non-match only.
    Follow a guard only when its other arm terminates. -/
private def walk (env : Env Route) (p : Path) (header : Header) : Expr → Step
  | .meter _ e => walk env (0::p) header e
  | .bind false [some id] v body =>
    if untouched v then
      let r := if load header v then Route.selector else route env (0::p) v
      walk (env.insert id r) (1::p) header body
    else ([],none)
  | .seq g body =>
    match bare g with
    | .setBuffer rhs =>
      match update env header rhs with
      | none => ([],none)
      | some r => walk env (1::p) r body
    | _ =>
      if header != .initial && exclusive env (0::p) g then
        (dispatch env (0::p) (some (selected body (1::p) none false)) false g,none)
      else if untouched g then walk env (1::p) header body
      else ([],none)
  | .branch c yes no =>
    if !untouched c then ([],none) else
    match route env (0::p) c with
    | .test k true loc =>
      if header == .initial then ([],none) else
      let rest := walk env (2::p) header no
      (⟨selected yes (1::p) none false,k,loc⟩ :: rest.1,rest.2)
    | .test k false loc =>
      if header == .initial then ([],none) else
      let rest := walk env (1::p) header yes
      (⟨selected no (2::p) none false,k,loc⟩ :: rest.1,rest.2)
    | _ =>
      if ends yes then walk env (2::p) header no
      else if ends no then walk env (1::p) header yes
      else ([],none)
  | .tuple xs => ([],transfer env header (.tuple xs))
  | .literal v => ([],transfer env header (.literal v))
  | _ => ([],none)

private def input (xs : List Route) : Env Route := Id.run do
  let mut env := {}
  for x in xs, i in [1:xs.length+1] do
    if !(x matches .other) then env := env.insert i x
  return env

/-- Some initial dispatchers send short calldata to a separate handler.
    If both arms just transfer, inspect each literal target with fresh
    registers. Neither arm contributes facts to the other one. -/
private def alternatives : Expr → List Transfer
  | .meter _ e => alternatives e
  | .bind false _ v body => if untouched v then alternatives body else []
  | .branch c a b =>
    if untouched c then [a,b].filterMap fun v => transfer {} .initial (bare v)
    else []
  | _ => []

/-- A single numeric transfer is a region tag. Use the destination's
    actual body and mark the shared source range for navigation. -/
private def redirect (table : Menu) (e : Entry) : Entry := Id.run do
  let some tag := literal? e.body | return e
  let some dest := table[tag]? | return e
  return {e with body := dest.term, path := dest.path, shared := true, kept := dest.kept}

/-- Walk the actual menu indices. The slots preserved by the producing
    arm precede its explicitly sent arguments. Only a non-match edge
    can continue a chain of selector tests. -/
private def follow (initial : Transfer) (table : Menu) : List Entry := Id.run do
  let mut current := initial
  let mut visited : Std.HashSet Nat := {}
  let mut found := []
  for _ in [:table.size] do
    if visited.contains current.tag then break
    visited := visited.insert current.tag
    let some arm := table[current.tag]? | break
    let (hits,hop) := walk (input current.args) arm.path current.header arm.term
    for hit in hits do
      let hit := {hit with kept := arm.kept}
      found := (if arm.kept.isSome then redirect table hit else hit) :: found
    let some next := hop | break
    let some keep := arm.kept | break
    if keep > current.args.length then break
    current := {next with args := current.args.take keep ++ next.args}
  return found.reverse

private def candidates (body : Expr) (table : Menu) : List Entry := Id.run do
  if table.isEmpty then return (walk {} [0] .initial body).1
  let .bind true names seed _ := body | return []
  unless names == (List.range names.length).map some do return []
  -- The first comparison can precede the loop, in the initializer
  -- that returns the complete register bank for a matched handler.
  let (hits,hop) := walk {} [0,0] .initial seed
  if !hits.isEmpty || hop.isSome then
    return hits.map (redirect table) ++ hop.toList.flatMap (follow · table)
  let [answers] := ((alternatives seed).map (follow · table)).filter (!·.isEmpty) | return []
  return answers

/-- Once a selector comparison fails, testing the same key on that path
    cannot select a second handler for the unchanged calldata word. -/
private def entries (body : Expr) (table : Menu) : List Entry := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out := []
  for entry in candidates body table do
    if seen.contains entry.key then continue
    seen := seen.insert entry.key
    out := entry :: out
  return out.reverse

end MemoryDispatch

/-- A transfer alone does not make every literal a symbolic index.
    In particular a constant field selector in a changing tuple must
    stay constant. Non-numeric origins outside the preserved prefix
    never establish a new array base on this scan. -/
private def joinLiteral (old : Value) (next : Saved) : Value :=
  match old,next with
  | .num i,.constant j => if i == j then .num i else .unknown
  | _,_ => .unknown

private theorem joinLiteral_iff (old : Value) (next : Saved) (n : Nat) :
    joinLiteral old next = .num n ↔ old = .num n ∧ next = .constant n := by
  unfold joinLiteral
  split
  · split <;> simp_all <;> omega
  · rename_i impossible
    constructor
    · intro h; contradiction
    · rintro ⟨rfl,rfl⟩
      exact False.elim (impossible n n rfl rfl)

/-- At a decoder backedge, the array data pointer can also be present
    in a mutable register. Retain it only when both incoming values
    identify the same input word at the canonical data offset. -/
private def joinInput (old : Value) (next : Saved) : Value :=
  match old,next with
  | .base i 32,.payload j => if i == j then .base i 32 else .unknown
  | _,_ => joinLiteral old next

private theorem joinInput_base_iff (old : Value) (next : Saved) (i : Nat) :
    joinInput old next = .base i 32 ↔ old = .base i 32 ∧ next = .payload i := by
  unfold joinInput
  split
  · split <;> simp_all <;> omega
  · rename_i impossible
    constructor
    · intro eq
      unfold joinLiteral at eq
      split at eq
      · split at eq <;> contradiction
      · contradiction
    · rintro ⟨rfl,rfl⟩
      exact False.elim (impossible i i rfl rfl)

private theorem save_payload_iff (v : Value) (i : Nat) :
    save v = .payload i ↔ v = .base i 32 := by
  unfold save
  split
  · simp
  · simp
  · simp
  · simp
  · rename_i impossible
    constructor
    · intro eq; contradiction
    · rintro rfl
      apply False.elim
      simp_all

/-- Keep a fact only when every observed self-edge agrees. An omitted
    register shortens the tuple, so lookup there also fails. -/
private def joinSuffix (initial : List Value) (edges : List (List Saved)) : List Value :=
  edges.foldl (List.zipWith joinInput) initial

private theorem joinSuffix_iff (initial : List Value) (edges : List (List Saved)) (j : Nat)
    {wanted : Value} {fact : Saved}
    (keep : ∀ x y, joinInput x y = wanted ↔ x = wanted ∧ y = fact) :
    (joinSuffix initial edges)[j]? = some wanted ↔
      initial[j]? = some wanted ∧ ∀ slots ∈ edges, slots[j]? = some fact := by
  induction edges generalizing initial with
  | nil => simp [joinSuffix]
  | cons slots edges ih =>
    change (joinSuffix (List.zipWith joinInput initial slots) edges)[j]? = _ ↔ _
    rw [ih,List.getElem?_zipWith]
    cases initial[j]? <;> cases k : slots[j]? <;> simp [k,keep,and_assoc]

private theorem joinSuffix_base_iff (initial : List Value) (edges : List (List Saved)) (j i : Nat) :
    (joinSuffix initial edges)[j]? = some (.base i 32) ↔
      initial[j]? = some (.base i 32) ∧ ∀ slots ∈ edges, slots[j]? = some (.payload i) :=
  joinSuffix_iff initial edges j (fun x y => joinInput_base_iff x y i)

private theorem joinSuffix_num_iff (initial : List Value) (edges : List (List Saved)) (j n : Nat) :
    (joinSuffix initial edges)[j]? = some (.num n) ↔
      initial[j]? = some (.num n) ∧ ∀ slots ∈ edges, slots[j]? = some (.constant n) := by
  apply joinSuffix_iff
  intro x y
  unfold joinInput
  split
  · split <;> simp
  · exact joinLiteral_iff _ _ _

/-- Merge only indexed field observations. The original array length
    and stride must still be present at exactly the same locations.
    The receiver cannot authorize a width, a new head, or an operand use. -/
private def withIndexed (p extra : Param) : Param :=
  if p.stride == extra.stride && !p.conflict && !extra.conflict && extra.indexed &&
      p.lengthRead.map (·.path) == extra.lengthRead.map (·.path) &&
      !extra.elementFields.isEmpty then
    {p with indexed := true,elementFields := extendFields p.elementFields extra.elementFields}
  else p

private theorem withIndexed_keeps (p extra : Param) :
    (withIndexed p extra).uses = p.uses ∧
    (withIndexed p extra).lengthRead = p.lengthRead ∧
    (withIndexed p extra).stride = p.stride ∧
    (∀ f ∈ p.elementFields, f ∈ (withIndexed p extra).elementFields) := by
  unfold withIndexed
  split
  · exact ⟨rfl,rfl,rfl,fun _ h => extendFields_keeps _ h⟩
  · exact ⟨rfl,rfl,rfl,fun _ h => h⟩

private structure Receiver where
  names : List (Option Nat)
  body : Expr
  path : Path

/-- A selector may produce values for an immutable tuple binding whose
    continuation consumes the array. Follow the actual arm path. Only
    result positions transmit values to that binding. A discarded
    expression and a new initializer interrupt the previous connection. -/
private def receiver? (e : Expr) (path : Path) (out : Option Receiver) :
    List Nat → Option Receiver
  | [] => out
  | i :: rest =>
    match e,i with
    | .meter _ a,0 => receiver? a (0::path) out rest
    | .branch _ a _,1 => receiver? a (1::path) out rest
    | .branch _ _ b,2 => receiver? b (2::path) out rest
    | .seq a _,0 => receiver? a (0::path) none rest
    | .seq _ b,1 | .bind _ _ _ b,1 => receiver? b (1::path) out rest
    | .bind w ns a b,0 =>
      let next := if !w && ns.length > 1 then some ⟨ns,b,1::path⟩ else none
      receiver? a (0::path) next rest
    | _,_ => none

private def recordPointer (s : Facts) : Value → Option Nat
  | .base i 32 =>
    if s.params[i]?.any (fun p => p.bounds && !p.conflict && p.stride.any (· > 32)) then
      some i else none
  | _ => none

/-- Project only known data pointers into the shared code. Use the
    stable loop scan even on the first iteration. A changing pointer
    cannot justify fields on later iterations. -/
private def receivedFields (body : Expr) (path : Path) (args : List Value) (s : Facts) :
    Facts := Id.run do
  if args.length < 2 then return s
  let arrays := args.filterMap (recordPointer s)
  if arrays.isEmpty then return s
  let 0::steps := path.reverse | return s
  let some dest := receiver? body [0] none steps | return s
  unless dest.names.length == args.length do return s
  let env := assign {} dest.names (args.map fun v =>
    if (recordPointer s v).isSome then v else .unknown)
  let (_,summary) := (scan env dest.path none dest.body).run
    {s with
      scope := dest.path,redirected := true,inLoop := true,checked := [],links := [],
      incoming := none,preserved := [],memory := {}}
  let mut params := s.params
  for i in arrays do
    let some p := params[i]? | continue
    if let some alt := summary.params[i]? then params := params.insert i (withIndexed p alt)
  return {s with params}

/-- A shared region can be its own loop header. If its transfer
    preserves an array base and advances a literal cursor, analyze
    the same syntax once with changing cursor values forgotten.
    The original scan still owns all fixed fields and scalar uses. -/
private def indexedArm (tag : Nat) (dest : Continuation) (preserved args : List Value)
    (start after : Facts) : Facts := Id.run do
  let some kept := dest.kept | return after
  let arrays := preserved.filterMap (recordPointer start)
  if arrays.isEmpty then return after
  -- Only this region's own self-transfer is a backedge here.
  let links := after.links.take (after.links.length - start.links.length)
  let suffix := args.tail.drop kept
  let edges := links.filterMap fun link =>
    if link.tag == tag then some (link.slots.drop kept) else none
  unless edges.any (fun slots =>
      (suffix.zip slots).any fun (a,b) =>
        match a,b with
        | .num n,.constant m => n != m
        | _,_ => false) do return after
  let common := joinSuffix suffix edges
  let env := bindSlots captured 0 {} (.num tag::(preserved ++ common))
  let (_,summary) := (scan env dest.path none dest.term).run
    {start with preserved,scope := dest.path,links := []}
  let mut params := after.params
  for i in arrays do
    let some p := params[i]? | continue
    let some alt := summary.params[i]? | continue
    params := params.insert i (withIndexed p alt)
  return {after with params}

/-- A selector can jump directly to a shared decoder. Its first reads
    determine the one arm that owns the parameters. Later continuations
    can contribute uses of these words, but their new heads have no
    position in the chosen arm. Stop on an ambiguous tag or a cycle. -/
private def propagate (table : Menu) (args : List Value) (initial : Facts) :
    Facts × Option Path := Id.run do
  if table.isEmpty then return (initial,none)
  let mut seen : Std.HashSet Nat := {}
  let mut values := args
  let mut state := {initial with redirected := true,guarded := true}
  let mut reads := initial
  let mut decoder := none
  for _ in [:48] do
    let .num tag::_ := values | break
    if seen.contains tag then break
    let some t := table[tag]? | break
    seen := seen.insert tag
    let env := bindSlots captured 0 {} values
    if t.kept.any (· > values.tail.length) then break
    let preserved := values.tail.take (t.kept.getD 0)
    let incoming := link state.checked true state.signBranch values
    let (out,more) := (scan env t.path none t.term t.kept.isSome).run
      {state with preserved,scope := t.path,incoming}
    let more := indexedArm tag t preserved values state more
    if reads.params.isEmpty && reads.conditional.isEmpty &&
        (!more.params.isEmpty || !more.conditional.isEmpty) then
      reads := more
      decoder := some t.path
    state := more
    if t.kept.isNone then break
    values := carried preserved out
  let params := reads.params.map fun i arg => state.params[i]?.getD arg
  -- Preserve alternate handoffs discovered while following a delayed
  -- decoder. A continuation can still consume a word after that split.
  return ({initial with params,conditional := reads.conditional,links := state.links},decoder)

private def Link.carriesHead (jump : Link) :=
  jump.slots.any (· matches .head _)

/-- First follow the direct uses of transferred words in source order.
    A long backedge can exhaust that search before a sibling is visited.
    When this occurs, or a continuation might reload a decoded input,
    give fresh destinations priority in a second bounded traversal.
    A saved width check also enables this priority on the first pass.
    Cache successors by the complete incoming tuple. Each such tuple
    is scanned at most once. Only uses of existing heads escape. -/
private def followUses (table : Menu) (start : Facts) : Facts := Id.run do
  if start.links.isEmpty then return start
  -- A checked word can be reloaded after a loop even if it is
  -- absent from all transfer slots. Give new targets priority
  -- within the same budget of complete incoming tuples.
  let spread := start.links.any (fun edge => !edge.checked.isEmpty)
  let mut known := start.params
  let mut explored : Std.HashMap Link (List Link) := {}
  let mut retry := false
  for fair in [false,true] do
    if fair && !(start.branchUses && retry) then break
    let mut todo := start.links.reverse
    let mut seen : Std.HashSet Link := {}
    let mut deferred := []
    let mut queued : Std.HashSet Nat := {}
    for _ in [:512] do
      if seen.size ≥ 128 then break
      if todo.isEmpty then
        todo := deferred.reverse
        deferred := []
      let jump::later := todo | break
      todo := later
      if !fair && !jump.carriesHead && jump.checked.isEmpty then
        retry := true
        continue
      let (dup,fresh) := seen.containsThenInsert jump
      if dup then continue
      seen := fresh
      let mut edges := []
      if let some old := explored[jump]? then
        edges := old
      else
        let some dest := table[jump.tag]? | continue
        let env := jump.environment
        let preserved := (List.range' 1 (dest.kept.getD 0)).map (fun i => env.getD i .unknown)
        let (_,more) := (scan env dest.path none dest.term dest.kept.isSome).run
          {params := known,redirected := true,guarded := true,preserved,
           branchUses := start.branchUses,resolveUses := start.resolveUses,scope := dest.path,
           signBranch := jump.signBranch,checked := jump.checked,incoming := some jump}
        known := known.map fun i p =>
          match more.params[i]? with
          | some next => retainUses p next
          | none => p
        if dest.kept.isSome then edges := more.links.reverse
        if !fair then explored := explored.insert jump edges
      if fair || spread then
        let mut first := []
        for edge in edges do
          if seen.contains edge then continue
          let (prior,tags) := queued.containsThenInsert edge.tag
          queued := tags
          if prior then deferred := edge::deferred
          else first := edge::first
        todo := first.reverse ++ todo
      else todo := edges ++ todo
    retry := retry || !todo.isEmpty
  return {start with params := known,links := []}

/-- A second scan may clarify an element type, never a different
    parameter, length origin, or ambiguous shape. -/
private def elementHint (strict guess : Param) : Option Classification := do
  guard (strict.path == guess.path && strict.word == guess.word &&
    strict.stride == some 32 && guess.stride == some 32 &&
    strict.copied && guess.copied && guess.indexed &&
    strict.lengthRead.map (·.path) == guess.lengthRead.map (·.path))
  let original := classify strict
  guard (original.candidate == "unknown[]" && !original.hint.conflict)
  let result := classify guess
  guard (result.kind == "array" && result.candidate != "unknown[]" && !result.hint.conflict)
  return result

private def conditionalElement (words : List Nat) (strict guess : Param) : Param :=
  match elementHint strict guess with
  | none => strict
  | some result => {strict with ifLengthsFit64 := some (words,result.candidate)}

/-- Additional hypotheses do not participate in primary classification.
    In particular, no uncertain width is turned into a validation. -/
private theorem classify_conditional (words : List Nat) (strict guess : Param) :
    classify (conditionalElement words strict guess) = classify strict := by
  unfold conditionalElement
  split <;> rfl

private def parameters (body : Expr) (masks : Masks) (table : Menu) (e : Entry) (branchUses : Bool)
    (profile : EntryGas) (resolve : Option Resolve) : List Param × Option Path := Id.run do
  let arena : Copies.Arena := if e.ready then .initial else .lost
  let read : List Nat → Bool → Std.HashMap Nat Param × Option Path := fun capped checkCharges =>
    -- Alternate scans can refine an array element, never a use site.
    let resolveUses := if capped.isEmpty && !checkCharges then resolve else none
    -- The incoming dispatcher values are not parameter evidence. Keep
    -- their slots unknown so a new head cannot move into an older slot.
    let handoff := !table.isEmpty && e.kept.isSome
    let preserved := List.replicate (e.kept.getD 0) Value.unknown
    let (xs,initial) := (scan {} e.path none e.body handoff).run
      {masks,branchUses,resolveUses,preserved,memory := {arena,capped,checkCharges}}
    let initial := if table.isEmpty then receivedFields body e.path xs initial else initial
    let (first,decoder) := propagate table (if handoff then carried preserved xs else []) initial
    let s := followUses table first
    (s.conditional.fold (fun (m : Std.HashMap Nat Param) i a => m.insertIfNew i a) s.params,decoder)
  let (actual,decoder) := read [] false
  let mut params := actual.values.mergeSort (·.word ≤ ·.word)
  if !branchUses || arena == Copies.Arena.lost then return (params,decoder)
  let copied := params.filter fun p => p.copied && (p.stride == some 32 || p.stride == some 1) &&
    p.lengthRead.isSome && !p.conflict
  if copied.isEmpty || copied.length > 16 ||
      !copied.any (fun p => (classify p).candidate == "unknown[]") then return (params,decoder)
  -- Resource evidence concerns the *effective byte range* only.
  -- Independent encoding checks retain precedence over this pass.
  if profile == .evm64 then
    let (paid,path) := read [] true
    if path == decoder then
      params := params.map fun p =>
        match paid[p.word]?.bind (elementHint p) with
        | some result => {p with item := result.hint,indexed := true,paidCopy := true}
        | none => p
  unless params.any (fun p => p.copied && (classify p).candidate == "unknown[]") do
    return (params,decoder)
  let words := copied.map (·.word)
  let (alternate,path) := read words false
  if path != decoder then return (params,decoder)
  let hints := params.map fun p =>
    match alternate[p.word]? with
    | none => p
    | some guess => conditionalElement words p guess
  return (hints,decoder)

/-- Analyze a shared continuation once, using its actual syntax path
    as the key. The selector comparisons keep their own positions. -/
private def functions (masks : Masks) (table : Menu) (body : Expr) (entries : List Entry)
    (branchUses := false)
    (profile : EntryGas := .unrestricted) (resolve : Option Resolve := none) : List FunctionLayout := Id.run do
  let mut cached : Std.HashMap Path (List Param × Option Path) := {}
  let mut out := []
  for entry in entries do
    let previous := if entry.shared then cached[entry.path]? else none
    let found := match previous with
      | some seen => seen
      | none => parameters body masks table entry branchUses profile resolve
    if entry.shared && previous.isNone then
      cached := cached.insert entry.path found
    let (params,decoder) := found
    out := FunctionLayout.mk entry.key entry.comparison (decoder.getD entry.path)
      (entry.shared || decoder.isSome) params :: out
  return out.reverse

/-- Interface facts used to compare two complete structuring plans.
    Reordering tests is allowed. Each original observation must still
    have a witness at the same selector and input word. Source positions
    are computed separately on the winning program. -/
inductive Observation where
  | selector (key : Nat)
  | head (key index : Nat)
  | encoding (key index : Nat) (candidate : String)
  | stride (key index size : Nat)
  | field (key index : Nat) (symbolic : Bool) (offset : Nat) (candidate : String)
  | role (key index : Nat) (kind : String)
  | nonzero (key index : Nat)
  | upper (key index limit : Nat)
  | checked (key index : Nat)
  deriving DecidableEq, Hashable

private def requirements (k : Nat) (p : Param) : List Observation := Id.run do
  let p := observed p
  let shape := classify p
  let i := p.word
  let mut out := [Observation.head k i]
  -- A comparison with zero is a use of a raw word. Both layouts must
  -- preserve it, even if one exposes an additional arithmetic use that
  -- rules out the tentative Boolean label. Checked Booleans retain
  -- both the encoding and the width check as well.
  let flag := shape.kind == "word" && shape.hint.boolean && !shape.hint.conflict
  if flag then out := .nonzero k i :: out
  if !shape.candidate.contains "unknown" && (!flag || shape.hint.checkedWidth) then
    out := .encoding k i shape.candidate :: out
  if shape.hint.checkedWidth && !shape.hint.conflict then out := .checked k i :: out
  if let some bound := p.bound then out := .upper k i bound.test.exclusive :: out
  if shape.kind == "word" && shape.candidate == "unknown" then
    if let some hint := inferredWord p (p.uses.map Anchor.toUse) then out := .encoding k i hint :: out
  if shape.isArray then out := .stride k i (p.stride.getD 0) :: out
  for f in shape.fields do out := .field k i false f.offset (fieldCandidate f) :: out
  for f in shape.indexed do out := .field k i true f.offset (fieldCandidate f) :: out
  for u in p.uses do out := .role k i u.role :: out
  return out

/-- Computed from the checked source expressions, without printer-only
    offsets or the optional instruction-level notes about elided masks. -/
def observations (body : Expr) (routes : List RegionPath) : List Observation :=
  (functions {} (menu body routes) body (dispatch {} [0] none false body)).flatMap fun f =>
    .selector f.selector :: f.params.flatMap (requirements f.selector)

def covers (current prior : List Observation) : Bool :=
  let seen := Std.HashSet.ofList current
  prior.all seen.contains

theorem covers_iff (current prior : List Observation) :
    covers current prior = true ↔ ∀ fact ∈ prior, fact ∈ current := by
  simp [covers,List.all_eq_true]

private def render (loc : Resolve) (finalOp : Span → Option String) (f : FunctionLayout) : Option Lean.Json := do
  let spans ← loc f.path
  let bytes := EvmSemantics.Data.Bytes.natToBytesPadded f.selector 4
  let selector := "0x" ++ String.ofList (hexChars bytes.data.toList)
  -- This interval identifies just the selected AST arm. A common
  -- prefix or return tail can lie outside it. A selector match alone
  -- does not define an independent program or an ABI signature.
  let body := visibleRange loc f.arm
  let flags := if f.shared then [("shared",Lean.toJson true)] else []
  let arm := if body.isEmpty then [] else [("branch", Lean.Json.mkObj (flags ++ body))]
  return Lean.Json.mkObj (range spans ++ arm ++ [("selector",Lean.toJson selector),
    ("params", Lean.toJson (f.params.filterMap (describe loc finalOp)))])

/-- Compare root-to-leaf paths in printer postorder, descendants before
    their parent. Only requested paths are reversed, sorted and indexed. -/
private def postorder : Path → Path → Bool
  | [],[] => true
  | [],_ => false
  | _,[] => true
  | i::is,j::js => if i == j then postorder is js else i < j

private def positions (requests : List Path) (formal reading : List Span) : Locations := Id.run do
  let mut paths := ((requests.map List.reverse).mergeSort postorder).map List.reverse
  let mut result : Locations := {}
  for a in formal, b in reading do
    let p::ps := paths | break
    if a.reversePath == p && b.reversePath == p then
      result := result.insert p (a,b)
      paths := ps.dropWhile (· == p)
  return result

/-- Only the pre-rewrite tree needs occurrence lookups during the scan.
    Direct document spans are still indexed in one batch. -/
private def publish (body : Expr) (masks : Masks) (table : Menu) (profile : EntryGas)
    (resolve : Option Resolve := none) : List FunctionLayout :=
  let direct := dispatch {} [0] none false body
  let entries := if direct.isEmpty then MemoryDispatch.entries body table else direct
  (functions masks table body entries true profile resolve).map fun f =>
    {f with params := f.params.map (observed · resolve)}

/-- Project candidate layouts onto an existing pair of checked projections.
    Offsets always come from the two distinct spans of the same AST node. -/
def analyzeWithSpans (doc : Document) (formal reading : List Span)
    (masks : Masks := {}) : Lean.Json :=
  let layouts := publish doc.body masks {} doc.entryGas
  let requests := layouts.flatMap fun f =>
    f.path :: f.arm :: f.params.flatMap fun a =>
      a.path :: (a.fields.map (·.path) ++ a.elementFields.map (·.path) ++
        a.uses.map (·.path) ++ a.bound.toList.map (·.path) ++
        a.initialUses.flatMap (fun (path,u) => [path,u.path]))
  let loc := positions requests formal reading
  Lean.toJson (layouts.filterMap (render (loc[·]?) (fun _ => none)))

/-- Follow the pre-extraction computations for type evidence. Resolve
    the resulting paths in the actual document at the corresponding call
    or declaration. Selectors and implicit input reads stay in the caller. -/
def analyzeOccurrences (body : Expr) (masks : Masks) (resolve : Path → Option (Span × Span))
    (routes : List RegionPath := []) (profile : EntryGas := .unrestricted)
    (finalOp : Span → Option String := fun _ => none) : Lean.Json :=
  -- The supplied syntax index already resolves paths. Use it directly
  -- instead of building and looking up a second hash table of deep paths.
  let layouts := publish body masks (menu body routes) profile (some resolve)
  Lean.toJson (layouts.filterMap (render resolve finalOp))

/-- Standalone replay for a parsed document without cached positions. -/
def analyze (doc : Document) : Lean.Json :=
  let (formal,reading) := doc.projections
  analyzeWithSpans doc formal.spans reading.spans

end Decompiler.High.Layouts
