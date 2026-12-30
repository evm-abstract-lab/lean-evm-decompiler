import EvmLang.Inline
import Std.Data.TreeMap.Basic
import Decompiler.High.Outline.Occurrences
import Decompiler.High.Outline.Verified
import Decompiler.High.Outline.WordRead
import Decompiler.High.Outline.ReadPair
import Decompiler.High.Outline.CheckedShare
import Decompiler.High.Outline.WordImage
import Decompiler.High.FastCheck

/-!
Bounded repeated-prefix search. The first prices are paid at the call;
the remaining tokens include all static prices. Fingerprints are only
search keys. An independent traversal constructs and checks the entire
function at each selected occurrence.
-/
namespace Decompiler.High.Outline
open EvmLang EvmLang.High EvmSemantics Occurrences

/-- The caller structure determines how to check a proposed extraction
    and how to map each original step into its declaration. -/
inductive Form where
  | linear
  | literalRead
  | payload
  | selection
  | imageChoice
  | imageChain (head : Nat)
  | checked
  | indexLoop
  | indexImage
  | wordLoop
  | wordImage
  | wordSuffix
  | replyBuffer
  | packing
  | forwarded
  | guarded (errors : Nat)
  | nested (callee count arity result : Nat)
  | wordWindow
  | predicate (testPrices : Nat)
  | lastIndex (calcPrices testPrices : Nat)
  deriving BEq, Inhabited

structure Proposal where
  first : Nat
  count : Nat
  inputs : List Nat
  live : List Nat
  form : Form
  deriving Inhabited

structure Use extends Proposal where
  function : Nat
  deriving Inhabited

structure Plan where
  functions : List Func := []
  sites : Std.HashMap Nat Use := {}
  saved : Nat := 0

namespace Search
open private EvmLang.High.Inline.weight EvmLang.High.Inline.first from EvmLang.Inline

private structure Group where
  starts : List Nat
  count : Nat
  weight : Nat
  score : Nat
  form : Form
  deriving Inhabited

private abbrev Buckets := Std.HashMap UInt64 (List Nat)

private def firstWindows (log : Log) : Buckets := Id.run do
  let mut classes : Buckets := {}
  for back in [:log.size-3] do
    let i := log.size-4-back
    let some a := log[i]?.join | continue
    unless a.next do continue
    let some b := log[i+1]?.join | continue
    unless b.next do continue
    let some c := log[i+2]?.join | continue
    unless c.next do continue
    let some d := log[i+3]?.join | continue
    if d.frame.isSome || d.packed.isSome || d.selection || d.forwarded.isSome then continue
    let key := mixHash (mixHash a.term b.full) (mixHash c.full d.full)
    classes := classes.alter key fun old => some (i::old.getD [])
  return classes

private def expand (log : Log) (starts : List Nat) (count weight : Nat)
    (groups : Array Group) : Nat → Array Group
  | 0 | 1 => groups
  | gas+2 => Id.run do
    unless starts.length ≥ 2 do return groups
    let mut next : Buckets := {}
    if gas > 0 then
      for i in starts do
        let some last := log[i+count-1]?.join | continue
        unless last.next do continue
        let some s := log[i+count]?.join | continue
        if s.frame.isSome || s.packed.isSome || s.selection || s.forwarded.isSome then continue
        next := next.alter s.full fun old => some (i::old.getD [])
    -- A strictly longer region with exactly the same uses subsumes
    -- this one. At a split keep the common part as well.
    let mut covered := false
    let mut result := groups
    for (_,part) in next do
      let j::_::_ := part | continue
      let some step := log[j+count]?.join | continue
      if part.length == starts.length && count % 4 != 0 then covered := true
      result := expand log part.reverse (count+1) (weight+step.weight) result (gas+1)
    if !covered then
      let score := (count + weight) * (starts.length-1)
      if score ≥ 32 then result := result.push ⟨starts,count,weight,score,.linear⟩
    return result

private def ordinary (s : Site) : Bool :=
  !s.selection && s.packed.isNone && s.frame.isNone && s.forwarded.isNone

/-- A pair of words with two varying inputs can share a single update.
    Keep literal mapping roots at the use rather than making a distinct
    function for every root. -/
private def pair (s : Site) : Bool :=
  match s.line.name,s.line.value with
  | none,.apply "abi.packed_store" _ [.buffer,.literal (.uint a),.var _,.literal (.uint b),.var _] =>
    (a == 0 && b == 32) || (a == 32 && b == 0)
  | _,_ => false

private abbrev Windows := Std.HashMap (UInt64 × Nat) (Nat × List Nat)

private def note (table : Windows) (key : UInt64) (count weight start : Nat) : Windows :=
  table.alter (key,count) fun g => some (weight,start::(g.map Prod.snd).getD [])

/-- A repeated decode can occupy a full line by itself. Keep an
    immediately joined reader in its consumer, and keep the short
    cursor spelling. The call still takes an explicit byte image. -/
private def wideDecode (s : Site) : Bool :=
  match s.line.name,s.line.value with
  | some _,.apply "unpack_bytes" _ [.apply "slice_zero_padded" _ [.buffer,_,_]] =>
    !s.mayInline && s.line.value != ErrorSyntax.cursor && !s.line.fees.isEmpty
  | _,_ => false

/-- Keep short cursor reads at the site. Cap the extra argument at
    five decimal digits and exclude unmetered or already dead results. -/
private def literalOffset? (s : Site) : Option Nat := do
  let ⟨addr,_⟩ ← WordRead.offset? s.line.value
  guard (addr != 64 && addr.toNat < 65536)
  return addr.toNat

private def shortWindows (log : Log) (p : Site) (i : Nat) (table : Windows) : Windows := Id.run do
  let table := if pair p then note table p.term 1 p.weight i
    else if wideDecode p then note table p.term 1 p.weight i
    else table
  unless p.next do return table
  let some b := log[i+1]?.join | return table
  unless ordinary b do return table
  let key := mixHash p.term b.full
  let weight := p.weight + b.weight
  -- Two pure bindings leave the caller's buffer intact. A call can
  -- return both names in one statement, even for an immutable read.
  let tandem := p.line.name.isSome && b.line.name.isSome && weight ≥ 9
  let table := if tandem || (p.line.name.isNone && b.line.name.isNone) then
      note table key 2 weight i else table
  unless b.next do return table
  let some c := log[i+2]?.join | return table
  unless ordinary c do return table
  return note table (mixHash key c.full) 3 (weight+c.weight) i

private def minimumUses (count : Nat) : Nat := if count == 1 then 6 else if count == 2 then 8 else 5

/-- After eliminating a second computation, two callers can remain.
    A pair with a branch bit already occupies five lines per call.
    This rule proposes sharing. Every lowered operand is still checked. -/
private def returnsChoice : Expr → Bool
  | .branch _ (.meter _ (.tuple [_,_,.literal (.boolean true)]))
      (.meter _ (.tuple [_,_,.literal (.boolean false)])) => true
  | _ => false

/-- A terminal value can consume every local in a straight-line run.
    Search bounded suffixes, omitting just the leading price from the
    key because that one stays with each invocation. Reuse the scan
    for isolated decisions, byte encoders and consecutive stores. -/
private def completeGroups (log : Log) (groups : Array Group) : Array Group × Buckets := Id.run do
  let mut buckets : Windows := {}
  let mut messages : Std.HashMap (UInt64 × Nat) (List Nat) := {}
  let mut selections : Buckets := {}
  let mut copies : Std.HashMap WordLoop.Template (List Nat) := {}
  let mut replies : Std.HashMap Forwarded.Costs (List Nat) := {}
  let mut images : Std.HashMap ReplyBuffer.Costs (List Nat) := {}
  let mut words : Std.HashMap Octets (List Nat) := {}
  let mut short : Windows := {}
  let mut tests : Buckets := {}
  let mut literals := []
  for back in [:log.size] do
    let last := log.size-1-back
    let some point := log[last]?.join | continue
    if let some c := point.wordLoop then
      copies := copies.alter c fun group => some (last::group.getD [])
      continue
    if let some c := point.replyBuffer then
      images := images.alter c fun group => some (last::group.getD [])
      continue
    if point.selection then
      selections := selections.alter point.term fun group => some (last::group.getD [])
      continue
    if let some c := point.forwarded then
      replies := replies.alter c fun group => some (last::group.getD [])
      continue
    if let some bytes := point.packed then
      words := words.alter bytes fun group => some (last::group.getD [])
      continue
    if let some (size,key) := point.frame then
      messages := messages.alter (key,size) fun group => some (last::group.getD [])
      continue
    if let some (.predicate test) := point.guarded then
      if point.visible == 1 && point.last ≤ last+2 && !point.line.fees.isEmpty then
        tests := tests.alter test.key fun starts => some (last::starts.getD [])
    if let some (.lastIndex key ..) := point.guarded then
      if point.visible == 2 && point.last ≤ last+3 && !point.line.fees.isEmpty then
        tests := tests.alter key fun starts => some (last::starts.getD [])
    short := shortWindows log point last short
    if point.line.name.isNone then continue
    if point.operands.isEmpty && point.last > last && !point.line.fees.isEmpty &&
        (literalOffset? point).isSome then
      literals := last::literals
    let some exit := point.ending | continue
    let mut code := exit.code
    let mut weight := exit.weight
    for i in [:min 24 (last+1)] do
      let first := last-i
      let some step := log[first]?.join | break
      if step.line.name.isNone || (i > 0 && !step.next) then break
      weight := weight+step.weight
      if i ≥ 2 && weight ≥ 15 then
        buckets := note buckets (mixHash code step.term) (i+1) weight first
      code := mixHash code step.full
  let mut result := groups
  for (_,starts) in selections do
    let i::_::_ := starts | continue
    let some step := log[i]?.join | continue
    let weight := step.weight
    let score := (starts.length-1)*weight
    if step.imageChoice.isSome then
      if starts.length ≥ 4 then result := result.push ⟨starts,step.span,weight,score,.imageChoice⟩
      continue
    if step.indexed then
      if step.span ≥ 7 || starts.length ≥ 3 then
        result := result.push ⟨starts,step.span,weight,score,.indexLoop⟩
      continue
    let paired := starts.length == 2 && returnsChoice step.line.value
    if starts.length < 3 && !paired then continue
    if step.checked then
      -- A checked helper also has a local result binding and a possible
      -- exit at every call. Leave short decisions at their original sites.
      if step.span ≥ 5 && weight ≥ 24 then
        result := result.push ⟨starts,step.span,weight,score,.checked⟩
    else if score ≥ 20 || paired then result := result.push ⟨starts,step.span,weight,score,.selection⟩
  for (_,starts) in copies do
    if starts.length ≥ 3 then
      let some step := log[starts.headD 0]?.join | continue
      result := result.push ⟨starts,step.span,step.weight,(starts.length-1)*step.weight,.wordLoop⟩
  for (_,starts) in images do
    if starts.length ≥ 3 then
      let some step := log[starts.headD 0]?.join | continue
      result := result.push ⟨starts,step.span,step.weight,(starts.length-1)*step.weight,.replyBuffer⟩
  -- Defer isolated helpers until after multi-line savings are known.
  for (_,starts) in replies do
    if starts.length ≥ 6 then result := result.push ⟨starts,1,8,0,.forwarded⟩
  for (_,starts) in words do
    if starts.length ≥ 6 then result := result.push ⟨starts,1,8,0,.packing⟩
  for ((_,count),starts) in messages do
    -- A smaller family must also pay for its declaration in guardSaving.
    if starts.length ≥ 6 then
      result := result.push ⟨starts,count,40,0,.payload⟩
  for ((_,count),(weight,starts)) in buckets do
    let _::_::_ := starts | continue
    let score := (weight+count)*(starts.length-1)
    -- Let a four-line window compete across different messages when
    -- the complete suffix has few uses. Longer or frequent exits also
    -- avoid copying the tail computation and its prices at every use.
    let savings := if count ≤ 4 && starts.length ≤ 4 then score else 2*score
    -- One call site may have disappeared when its return window
    -- became a direct field. Still consider the remaining pair if
    -- the shared block is substantial. Selection checks its net cost.
    if score ≥ 48 || (starts.length == 2 && score ≥ 24) then
      result := result.push ⟨starts,count,weight,savings,.payload⟩
  let mut tiny := #[]
  let mut pairs := #[]
  -- Keep wide single loads after every multi-line opportunity.
  let mut singles := #[]
  for ((_,count),(weight,starts)) in short do
    let n := starts.length
    if n ≥ minimumUses count then
      let g := Group.mk starts count weight (weight*(n-1)) .linear
      if count == 1 && (log[starts.headD 0]?.join).any (·.line.name.isSome) then
        if n ≥ 16 then singles := singles.push g
      else if count == 2 && (log[starts.headD 0]?.join).any (·.line.name.isSome) then
        pairs := pairs.push g
      else tiny := tiny.push g
  let mut sorted := result.qsort preferred ++ tiny.qsort preferred ++ pairs.qsort preferred
  if literals.length ≥ 20 then sorted := sorted.push ⟨literals,1,7,0,.literalRead⟩
  return (sorted ++ singles.qsort preferred,tests)
where
  preferred (a b : Group) :=
    a.score > b.score || (a.score == b.score && (a.starts.headD 0 < b.starts.headD 0 ||
      (a.starts.headD 0 == b.starts.headD 0 &&
        ((a.form == .payload && b.form != .payload) || (a.form == b.form && a.count > b.count)))))

private def groups (log : Log) : Array Group × Buckets := Id.run do
  let mut out := #[]
  for (_,starts) in firstWindows log do
    let i::_::_ := starts | continue
    let mut weight := 0
    for j in [i:i+4] do
      if let some s := log[j]?.join then weight := weight + s.weight
    out := expand log starts 4 weight out 30
  return completeGroups log out

/-- Names are numbered by first use for inputs and by statement position
    for internal values. An edge to a fee counts as an ordinary use.
    A value used by the suffix is part of the return tuple. -/
private def candidate (log : Log) (first count : Nat) (terminal : Bool) : Option (UInt64 × Proposal) := do
  let mut key := (0 : UInt64)
  let mut inside : List (Nat × Nat) := []
  let mut free : List (Nat × Nat) := []
  let mut live := []
  let mut dirty := false
  for j in [:count+terminal.toNat] do
    let s ← log[first+min j (count-1)]?.join
    let operands ← if j == count then s.ending.map (·.inputs)
      else if j == 0 then some s.operands else some (s.charges ++ s.operands)
    for name in operands do
      if let some index := inside.lookup name then
        key := mixHash key (hash (index*2))
      else
        let n := free.length
        if n > 10 then return ← none
        let arg := (free.lookup name).getD n
        if arg == n then free := (name,n)::free
        key := mixHash key (hash (arg*2+1))
    if j == count then break
    if let some name := s.line.name then
      inside := (name,j)::inside
      if !terminal && first+count ≤ s.last then
        key := mixHash key (hash (j+1024))
        live := name::live
    else dirty := true
  guard (live.length ≤ 6)
  if terminal then guard (!dirty)
  else if dirty then guard (live.isEmpty || live.length < inside.length)
  else guard (!live.isEmpty)
  return (key,⟨first,count,(free.reverse.map Prod.fst),live.reverse,if terminal then .payload else .linear⟩)

/- A flag can reach a branch directly, through a negation or through
    a conversion back to a word. A branch fee also needs a boolean.
    This is a proposal only. Check the entire body again, including
    every ordinary use of the same parameter and all hidden prices. -/
mutual
private def usedAsFlag (n : Nat) (expected : Bool) : Expr → Bool
  | .var k => expected && n == k
  | .meter fs e => fs.any (fun f => match f with
      | .branch k .. => n == k
      | _ => false) || usedAsFlag n expected e
  | .bind _ names v e =>
    usedAsFlag n false v || (!names.contains (some n) && usedAsFlag n expected e)
  | .seq v e => usedAsFlag n false v || usedAsFlag n expected e
  | .branch c a b =>
    usedAsFlag n true c || usedAsFlag n expected a || usedAsFlag n expected b
  | .apply op _ args => flagArguments n (op == "!" || op == "bool.word") args
  | .tuple args => flagArguments n false args
  | _ => false
termination_by structural e => e

private def flagArguments (n : Nat) (expected : Bool) : List Expr → Bool
  | [] => false
  | e::es => usedAsFlag n expected e || flagArguments n expected es
termination_by structural es => es
end

/-- Changing a scalar type preserves its capture position. The fixed
    language infers the advertised results in the exact pure context
    of the proposed declaration. Callers are checked on publication. -/
private structure Inferred (args : List (Nat × Ty)) (body : Expr) where
  params : List (Nat × Ty)
  results : List Ty
  same : params.map Prod.fst = args.map Prod.fst
  typed : EvmLang.High.infer {vars := params.map fun (n,t) => (n,(t,false))} body = some results

private def inferBody? (args : List (Nat × Ty)) (body : Expr) :
    Option (Inferred args body) := do
  if let some checked := attempt args rfl then return checked
  let revised := args.map fun (n,t) =>
    (n,if t == .number && usedAsFlag n false body then .boolean else t)
  guard (revised != args)
  attempt revised (by simp [revised, List.map_map, Function.comp_def])
where
  attempt (params : List (Nat × Ty)) (same : params.map Prod.fst = args.map Prod.fst) :
      Option (Inferred args body) := do
    let ⟨ts,ok⟩ ← (FastCheck.infer {vars := params.map fun (n,t) => (n,(t,false))} body).attach
    return ⟨params,ts,same,by rw [← FastCheck.infer_eq]; exact ok⟩

/-- If the original signature worked, both the signature and the
    entire result tuple are unchanged. -/
private theorem inferBody?_original (args : List (Nat × Ty)) (body : Expr) (ts : List Ty)
    (ok : EvmLang.High.infer {vars := args.map fun (n,t) => (n,(t,false))} body = some ts) :
    (inferBody? args body).map (fun r => (r.params,r.results)) = some (args,ts) := by
  let plain : Inferred args body := ⟨args,ts,rfl,ok⟩
  have hit : FastCheck.infer {vars := args.map fun (n,t) => (n,(t,false))} body = some ts :=
    (FastCheck.infer_eq _ _).trans ok
  have chosen : inferBody?.attempt args body args rfl = some plain := by
    unfold inferBody?.attempt
    exact Option.bind_eq_some_iff.mpr ⟨⟨ts,hit⟩,by simpa using hit,rfl⟩
  rw [inferBody?,chosen]
  rfl

private def build? (log : Log) (id : Nat) (p : Proposal) (args : Parameters)
    (first : Line) (rest : List Line) : Option Func := do
  let fn ← lower args.root (stripped first rest)
  let live ← p.live.mapM fun n => fn.finalNames.refs.lookup n
  let outputs := if writes (first::rest) then live ++ [fn.finalNames.current] else live
  let body ← if p.form == .payload then do
      let goal ← (log[p.first+p.count-1]?.join).bind (·.ending)
      let result ← Payload.prepare fn.finalNames goal.exit
      pure (block fn.lines result.term)
    else some (block fn.lines (yieldValues outputs))
  let checked ← inferBody? args.signature body
  guard (if p.form == .payload then checked.results == [.bytes]
    else checked.results.length == outputs.length)
  return ⟨id,checked.params,checked.results,body⟩

private def function? (log : Log) (id : Nat) (p : Proposal) : Option Func := do
  let first::rest ← (log.extract p.first (p.first+p.count)).toList.mapM (Option.map Site.line) | none
  if let n::ns := p.inputs then
    if let some f := build? log id p (.words n ns) first rest then return f
  build? log id p (.buffered p.inputs) first rest

private def selection? (id : Nat) (s : Site) (imageOnly : Bool) : Option Func :=
  if let some slots := s.imageChoice then do
    let p ← ImageChoice.propose? slots.length s.line.value
    let c ← ImageChoice.compile p s.operands
    let checked ← inferBody? (Parameters.buffered s.operands).signature c.body
    guard (checked.results.length == slots.length+1 && checked.results.getLast? == some .bytes)
    return ⟨id,checked.params,checked.results,c.body⟩
  else if s.indexed then do
    let ⟨p,_⟩ ← IndexLoop.parse? s.line.value
    let t ← IndexLoop.lower? p s.operands
    let f := t.declaration id (!imageOnly)
    let ty ← FastCheck.infer {vars := f.params.map fun (k,v) => (k,(v,false))} f.body
    guard (ty == f.result)
    return f
  else build false <|> build true
where
  build (image : Bool) : Option Func := do
    let names := Selection.root image s.operands
    let body ← if s.checked then (Checked.lower image names s.line.value).map Subtype.val
      else (Selection.lower image names s.line.value).map Subtype.val
    let params : List (Nat × Ty) := (Selection.indices image s.operands).map fun k =>
      (k,if image && k == 0 then .bytes else .number)
    let checked ← inferBody? params body
    guard (!checked.results.isEmpty && checked.results.length ≤ 6)
    return ⟨id,checked.params,checked.results,body⟩

private def freeAt (busy : Array Bool) (first count : Nat) : Bool := Id.run do
  for i in [first:first+count] do if busy[i]?.getD true then return false
  return true

/-- A three-statement region can already occupy just two visible lines.
    A call with a live result followed by a buffer update also needs two.
    In that case reserve space for the declaration and for any inputs
    that cease to be textually inlined at the use. -/
private def compactUpdate (log : Log) (first : Nat) : Bool := Id.run do
  let mut write := false
  let mut short := false
  for j in [first:first+3] do
    let some s := log[j]?.join | return false
    match s.line.name with
    | none => write := true
    | some name =>
      if j < first+2 && s.last == j+1 && s.weight ≤ 10 then
        if (log[j+1]?.join).any (·.operands.contains name) then short := true
  return write && short

/-- Use narrow function numbers at the most frequent sites. This also
    shortens repeated table lookups when checking and executing calls.
    Bodies contain no calls at this stage. The normal proof construction
    subsequently checks each use against its actual reordered entry. -/
private def number (table : Array Func) (sites : Std.HashMap Nat Use) (saved : Nat) : Plan := Id.run do
  if table.size ≤ 10 then return ⟨table.toList,sites,saved⟩
  let mut count := Array.replicate table.size 0
  for (_,use) in sites do count := count.modify use.function (· + 1)
  let counts := count
  let ranked := table.qsort fun a b =>
    let x := counts[a.name]?.getD 0
    let y := counts[b.name]?.getD 0
    x > y || (x == y && a.name < b.name)
  let mut order := Array.replicate table.size 0
  for item in ranked, i in [:ranked.size] do order := order.set! item.name i
  let ids := order
  let functions := ranked.mapIdx fun n f => {f with name := n}
  let calls := sites.map fun _ use => {use with function := ids[use.function]?.getD use.function}
  return ⟨functions.toList,calls,saved⟩

/-- Estimate the number of visible statements saved by turning a pair
    into a tuple. Immediate uses can already be inlined in the fixed
    language. Also allow for an incoming value which would no longer
    inline into the first member once there is a call. -/
private def pairLines (log : Log) (p : Proposal) : Nat := Id.run do
  let i := p.first
  let some last := log[i+1]?.join | return 0
  if last.last ≤ i+3 && EvmLang.High.Inline.weight last.line.value ≤ 9 then return 0
  if i > 0 then
    if let some before := log[i-1]?.join then
      if before.next && before.last == i &&
          before.line.name.any p.inputs.contains then return 0
  return 1

/-- An address calculation followed by its paid load can share a
    single word result. The address typically inlines in the reader,
    but its name remains necessary for the second memory charge. -/
private def pairedRead (log : Log) (p : Proposal) : Bool := Id.run do
  unless p.form == .linear && p.count == 2 && p.live.length == 1 do return false
  let some a := log[p.first]?.join | return false
  let some b := log[p.first+1]?.join | return false
  let some index := a.line.name | return false
  let .apply "unpack_bytes" [.uint 256] [.apply "slice_zero_padded" []
      [.buffer,.var addr,.literal (.uint n)]] := b.line.value | return false
  let followsPointer := match a.line.value with
    | .apply "unpack_bytes" [.uint 256] [.apply "slice_zero_padded" []
        [.buffer,.var _,.literal (.uint width)]] => width == 32
    | _ => false
  return index == addr && n == 32 && (!b.mayInline || followsPointer) && b.charges.contains index

/-- Once the next statement is a linear or payload call, the fixed
    codec no longer joins the preceding binding into its arguments. -/
private theorem first_use {q line tail} (r : Recipe q line tail) (id n : Nat) (v : Expr) :
    EvmLang.High.Inline.first n (r.use id v) = false := by
  unfold Recipe.use
  cases r.outputs <;> rfl

/-- The scan records a possible immediate use. The printer also needs
    exactly one visible reference. Check the immediate consumer and the
    recorded last use without walking the intervening statements. -/
private def separateRead (log : Log) (sites : Std.HashMap Nat Use) (s : Site)
    (result next : Nat) : Bool := Id.run do
  if !s.mayInline || s.visible > 1 then return true
  if s.next then
    if let some use := sites[next]? then
      -- Selected decisions also put the test inside a function.
      if use.form == .linear || use.form == .payload ||
          use.form == .selection || use.form == .checked then return true
    if let some t := log[next]?.join then
      if ordinary t && t.operands.count result > 1 then return true
  -- A hidden fee or an unlogged tail can also set 'last'. Require a
  -- distinct, connected statement with the word in its value.
  return s.last > next && (log[s.last-1]?.join).any (·.next) &&
    (log[s.last]?.join).any (fun t => ordinary t && t.operands.contains result)

/-- Keep the multi-line candidates first. Estimate how many of the
    remaining reads the fixed-address families could already claim.
    An extra argument costs at most seven columns. Replacing a full
    decode saves over thirty. Require at least a quarter new sites.
    Only open a new family without an existing frequent address when
    enough distinct reads justify a separate declaration. -/
private def literalReads? (log : Log) (busy : Array Bool) (sites : Std.HashMap Nat Use)
    (starts : List Nat) : Option (List (Nat × Nat)) := do
  let mut addresses : Std.HashMap Nat Nat := {}
  let mut available := []
  for pos in starts do
    if busy[pos]?.getD true then continue
    let some s := log[pos]?.join | continue
    let some n := s.line.name | continue
    if !separateRead log sites s n (pos+1) then continue
    let addr ← literalOffset? s
    addresses := addresses.alter addr fun old => some (old.getD 0 + (!s.mayInline).toNat)
    available := (pos,n)::available
  let n := available.length
  guard (n ≥ 20 && addresses.size ≥ 2)
  let mut extra := n
  let mut peak := 0
  for (_,count) in addresses do
    if count ≥ 16 then extra := extra - count
    peak := max peak count
  guard ((peak ≥ 20 || n ≥ 64) && extra * 4 ≥ n)
  return available

/-- Pair only independently selected readers. The first line must
    lead directly to the second, with its exact word price. The second
    address may differ at every invocation. Keep enough separate sites
    to pay for both declarations, and never overlap two calls. -/
private def readPairs? (log : Log) (available : List (Nat × Nat)) :
    Option (List (Nat × Nat) × List (Nat × Nat × Nat)) := do
  guard (available.length ≥ 2*16 + 12)
  let mut pending : Option (Nat × Nat) := none
  let mut singles := []
  let mut pairs := []
  for (i,k) in available.reverse do
    if let some (j,n) := pending then
      if i == j+1 && n != k && (log[j]?.join).any (·.next) then
        let line ← log[i]?.join
        let addr ← literalOffset? line
        if line.line.fees == ReadPair.fees (.const addr) then
          pairs := (j,n,k)::pairs
          pending := none
          continue
      singles := (j,n)::singles
    pending := some (i,k)
  if let some item := pending then singles := item::singles
  guard (pairs.length ≥ 16 && singles.length ≥ 12)
  return (singles,pairs)

/-- Require a metered address more costly than the decoder itself,
    such as a base plus a header and a scaled index. Keep that address
    local to the helper for the exact MLOAD charge and return the word. -/
private def meteredRead (log : Log) (sites : Std.HashMap Nat Use) (p : Proposal) : Bool := Id.run do
  let some a := log[p.first]?.join | return false
  let some b := log[p.first+1]?.join | return false
  unless a.weight > b.weight && !a.line.fees.isEmpty && !p.inputs.isEmpty &&
      p.inputs.length ≤ 2 do return false
  let some result := b.line.name | return false
  let .apply "unpack_bytes" [.uint 256] [.apply "slice_zero_padded" []
      [.buffer,.var addr,.literal (.uint n)]] := b.line.value | return false
  return a.line.name == some addr && p.live == [result] && addr != result && n == 32 &&
    b.line.fees.contains (.memory 3 (.var addr) (.const 32) 0) &&
    separateRead log sites b result (p.first+2)

private def recoverReader (log : Log) (sites : Std.HashMap Nat Use) (p : Proposal) : Bool := Id.run do
  unless meteredRead log sites p do return false
  if p.first > 0 then
    if let some prev := log[p.first-1]?.join then
      if prev.next && prev.mayInline && prev.visible < 2 && prev.line.name.any p.inputs.contains then return false
  return true

/-- Reserve the lines of the declaration and two copies of the
    message in its body. Use a 32-column allowance per declaration
    line, and estimate 36 columns plus the message for replacing an
    indented error guard with a call. An isolated exit is already one
    line. These estimates only rank proposed rewrites. -/
private def guardSaving (log : Log) (sites : List Proposal) (count : Nat) : Nat := Id.run do
  let mut guards := 0
  let mut width := 0
  for p in sites do
    if let some len := (log[p.first]?.join).bind (·.guardMessageBytes) then
      guards := guards+1
      width := max width len
  let declaration := count+3
  if guards * (width+36) < 32*declaration + 2*width then return 0
  return 2*guards-declaration

/-- A long window may lose some of its sites to an earlier selection.
    Keep its reduced score in a separate queue. Resolve ties by the
    original order and drain that queue before the short windows. -/
private structure Agenda where
  pos : Nat := 0
  deferred : Std.TreeMap (Nat × Nat) Group
    (fun a b => if a.1 == b.1 then compare a.2 b.2 else compare a.1 b.1) := {}

private def Agenda.pop (q : Agenda) (all : Array Group) : Option (Group × Nat × Agenda) := do
  let raw := all[q.pos]?
  if let some (key,group) := q.deferred.maxEntry? then
    if raw.all (fun g => (g.form == .linear && g.count < 4) || g.score ≤ key.1) then
      return (group,key.2,{q with deferred := q.deferred.erase key})
  let group ← raw
  return (group,all.size-q.pos,{q with pos := q.pos+1})

/-- These terminal families run after the competing prefixes. Their
    sites cannot be swallowed by those prefixes. A forwarded reply is
    a separate terminal and a complete error frame was marked during
    scanning. Count actual guard sites, not standalone one-line exits. -/
private def frequentExit (log : Log) (g : Group) : Bool :=
  g.score == 0 && match g.form with
    | .forwarded => g.starts.length ≥ 16
    | .payload => (g.starts.countP fun i =>
        (log[i]?.join).any (·.guardMessageBytes.isSome)) ≥ 16
    | _ => false

/-- A frequent exit may use the extra four slots also available to a
    frequent short reader. If an earlier shared branch can already pay
    for eight copies of its arm, let it use the full ordinary quota.
    Its space saving can exceed that of a complete guard family. -/
private def capacity (frequent branch : Bool) (held : Nat) : Nat :=
  if frequent then 132 else if branch then 128 else 128 - held

/-- Ordinary work leaves the requested margin at the bottom of the
    shared table. A recurring branch can use part of that margin but
    still leaves the four slots for frequent readers and exits. -/
private theorem capacity_le (frequent branch : Bool) (held : Nat) :
    capacity frequent branch held ≤ 132 ∧
      (frequent = false → capacity frequent branch held + 4 ≤ 132) ∧
      (frequent = false → branch = false → held ≤ 16 →
        capacity frequent branch held + held = 128) := by
  cases frequent <;> cases branch <;> simp [capacity] <;> omega

/-- Each additional family has a real declaration template and a set
    of disjoint callers. The checked pass validates each invocation. -/
structure Tests where
  template : Func
  callers : List Proposal

private def testAt? (log : Log) (i : Nat) : Option (Func × Proposal) := do
  let point ← log[i]?.join
  let some n := point.line.name | none
  match point.guarded with
  | some (.predicate item) =>
    let ρ := initial item.inputs
    let v ← liftValue ρ point.line.value
    let c ← liftValue (ρ.save n) item.test
    let body := Expr.bind false [some ρ.next] v.term c.term
    let f : Func := ⟨0,(Parameters.buffered item.inputs).signature,[.boolean],body⟩
    return (f,⟨i,2,item.inputs,[],.predicate item.fees.length⟩)
  | some (.lastIndex _ addr result middleWidth gate) =>
    let ρ := initial [addr]
    let v ← liftValue ρ point.line.value
    let valid := Expr.apply "!=" [] [.var ρ.next,.literal (.uint 0)]
    let last := Expr.apply "-" [] [.var ρ.next,.literal (.uint 1)]
    let body := Expr.bind false [some ρ.next] v.term (.tuple [valid,last])
    let f : Func := ⟨0,(Parameters.buffered [addr]).signature,[.boolean,.number],body⟩
    return (f,⟨i,3,[addr],[result],.lastIndex middleWidth gate⟩)
  | _ => none

/-- Only consider tests after the ordinary search. Each family must
    remove enough repeated text to pay for a new declaration. A hash
    collision or a different pattern of repeated parameters cannot
    justify a call to a different test. -/
private def testFamilies (log : Log) (busy : Array Bool) (tests : Buckets) : List Tests := Id.run do
  let mut out : List Tests := []
  for (_,starts) in tests do
    if starts.length < 8 then continue
    let some i := starts.head? | continue
    let some (f,prototype) := testAt? log i | continue
    let available := starts.filter (fun i => freeAt busy i prototype.count)
    if available.length < 8 then continue
    unless FastCheck.infer {vars := f.params.map fun (n,t) => (n,(t,false))} f.body == some f.result do continue
    let callers := available.filterMap fun j => do
      let (other,p) ← testAt? log j
      guard (p.count == prototype.count && other == f)
      return p
    if callers.length ≥ 8 then out := ⟨f,callers⟩::out
  return out

/-- Install extra tests after all ordinary callers and nested bodies
    have been numbered. A failed call check leaves that plan available. -/
def withTests? (tests : List Tests) (plan : Plan) : Option Plan := do
  guard (!tests.isEmpty)
  let mut table := plan.functions.toArray
  let mut sites := plan.sites
  for group in tests do
    if table.size ≥ 128 then break
    let id := table.size
    table := table.push {group.template with name := id}
    for p in group.callers do
      for i in [p.first:p.first+p.count] do guard (!sites.contains i)
      sites := sites.insert p.first ⟨p,id⟩
  guard (sites.size > plan.sites.size)
  return {plan with functions := table.toList,sites}

def collectWithTests (log : Log) : Plan × List Tests := Id.run do
  let mut table := #[]
  let mut sites : Std.HashMap Nat Use := {}
  let mut busy := Array.replicate log.size false
  let mut saved := 0
  let mut lines := 0
  let mut guardLines := 0
  -- A frequent reader or pair of scalar operations can save more
  -- than a much longer body with few callers. Reserve a few slots
  -- after the main table fills and require actual reuse per family.
  let (all,tests) := groups log
  let mut held := if all.size < 128 then 0 else min 16 (all.countP (frequentExit log))
  let mut agenda : Agenda := {}
  -- A deferral removes at least one start and can happen again only
  -- after a new declaration was installed. Bound even that worst case.
  for _ in [:133 * all.size] do
    if table.size ≥ 132 then break
    let some (family,rank,rest) := agenda.pop all | break
    agenda := rest
    let frequent := family.form == .linear && (family.count == 1 || family.count == 2) &&
      family.starts.length ≥ (if family.count == 1 then 128 else 32) &&
      (log[family.starts.headD 0]?.join).any (·.line.name.isSome)
    let late := held > 0 && frequentExit log family
    if late then held := held - 1
    let recurring := held > 0 && family.form == .selection && family.starts.length ≥ 8
    let slots := capacity (frequent || late) recurring held
    if table.size ≥ slots then continue
    if family.form == .selection || family.form == .checked || family.form == .indexLoop ||
        family.form == .wordLoop || family.form == .replyBuffer || family.form == .imageChoice then
      let available := family.starts.filter (fun i => freeAt busy i family.count)
      let i::_::_ := available | continue
      let some step := log[i]?.join | continue
      if family.form == .imageChoice && available.length < 4 then continue
      if available.length < 3 && (family.form != .indexLoop || family.count < 7) &&
          (family.form != .selection || !returnsChoice step.line.value) then continue
      let id := table.size
      -- The local-use scan proposes a single-result helper only if
      -- every caller discards the word. Each caller must still check
      -- its entire continuation under the smaller scope.
      let imageOnly := step.indexed && available.all fun pos =>
        (log[pos]?.join).any (fun h => h.line.name.isSome && h.last ≤ pos)
      let dropCursors := step.wordLoop.isSome && available.all fun pos =>
        (log[pos]?.join).any (fun h =>
          h.cursors.isSome && !h.line.fees.isEmpty && h.last ≤ pos)
      let form := if imageOnly then Form.indexImage
        else if dropCursors then Form.wordImage else family.form
      let some f := (match step.wordLoop,step.replyBuffer with
        | some c,_ => some (if dropCursors then WordLoop.imageDecl id c else WordLoop.declaration id c)
        | _,some c => some (ReplyBuffer.declaration id c)
        | _,_ => selection? id step imageOnly) | continue
      table := table.push f
      for pos in available do
        if let some hit := log[pos]?.join then
          let live := if hit.indexed && hit.last > pos then hit.line.name.toList
            else hit.imageChoice.getD []
          sites := sites.insert pos ⟨⟨pos,hit.span,hit.operands,live,form⟩,id⟩
          for i in [pos:pos+hit.span] do busy := busy.set! i true
      saved := saved + (available.length-1)*family.weight
      lines := if step.checked || step.imageChoice.isSome then lines
        else if step.indexed then lines + (6*available.length - 12)
        else if step.wordLoop.isSome || step.replyBuffer.isSome then lines + 8*available.length - 15
        else lines + 4*available.length - 8
      continue
    if family.form == .literalRead then
      if lines < 5 then continue
      let some available := literalReads? log busy sites family.starts | continue
      let id := table.size
      table := table.push (WordRead.declaration id)
      let (singles,pairs) := if table.size < slots then
          (readPairs? log available).getD (available,[])
        else (available,[])
      if !pairs.isEmpty then
        let pair := table.size
        table := table.push (ReadPair.declaration pair)
        for (pos,n,k) in pairs do
          sites := sites.insert pos ⟨⟨pos,2,[],[n,k],.literalRead⟩,pair⟩
          busy := (busy.set! pos true).set! (pos+1) true
      for (pos,result) in singles do
        sites := sites.insert pos ⟨⟨pos,1,[],[result],.literalRead⟩,id⟩
        busy := busy.set! pos true
      saved := saved + 3*available.length
      lines := lines-4
      continue
    if family.form == .forwarded then
      let i::_ := family.starts | continue
      let some c := (log[i]?.join).bind (·.forwarded) | continue
      let id := table.size
      table := table.push (Forwarded.declaration id c)
      for pos in family.starts do
        sites := sites.insert pos ⟨⟨pos,1,[],[],.forwarded⟩,id⟩
      saved := saved + 8 * (family.starts.length-1)
      -- These savings cannot subsidize unrelated one-line wrappers.
      continue
    if family.form == .packing then
      let i::_::_ := family.starts | continue
      let some bytes := (log[i]?.join).bind (·.packed) | continue
      -- A repeated prefix can pay for its own four-line declaration
      -- even when elimination has removed the surrounding helpers.
      -- Reserve 32 columns for each extra line and allow a three-digit
      -- function number in the saved prefix and packing syntax.
      let width := 2*bytes.length
      if lines < 4 && family.starts.length*(26+width) < 72+width+4*32 then continue
      let id := table.size
      table := table.push (Packing.declaration id bytes)
      for pos in family.starts do
        sites := sites.insert pos ⟨⟨pos,1,[],[],.packing⟩,id⟩
      saved := saved + 6 * (family.starts.length-1)
      lines := lines-4
      continue
    let long := family.form == .linear && family.count ≥ 4
    if long && !table.isEmpty then
      let free := family.starts.filter (fun i => freeAt busy i family.count)
      let _::_::_ := free | continue
      let score := (family.count + family.weight) * (free.length-1)
      if score < family.score then
        if score ≥ 32 then
          let updated := {family with starts := free,score}
          agenda := {agenda with deferred := agenda.deferred.insert (score,rank) updated}
        continue
    let mut choices : Std.HashMap UInt64 (List Proposal) := {}
    let mut last := 0
    for i in family.starts do
      if i < last || (!long && !freeAt busy i family.count) then continue
      let some (key,p) := candidate log i family.count (family.form == .payload) | continue
      -- A call also interrupts inlining of its address operand.
      if p.count == 1 && !p.live.isEmpty && i > 0 then
        if let some prev := log[i-1]?.join then
          if prev.next && prev.mayInline && prev.line.name.any p.inputs.contains then continue
      last := i + family.count
      choices := choices.alter key fun old => some (p::old.getD [])
    for (_,occurs) in choices do
      if table.size ≥ slots then break
      let first::_::_ := occurs | continue
      -- If the chosen occurrence might inline, a pair with just one
      -- result would miss the line-credit threshold. A subgroup can
      -- still warrant extraction on its own, without changing the
      -- selection of existing multi-result or unambiguous readers.
      let rescue := first.count == 2 && first.form == .linear &&
        first.live.length == 1 && !pairedRead log first
      let occurs := if rescue then occurs.filter (recoverReader log sites) else occurs
      let p::_::_ := occurs | continue
      let n := occurs.length
      if table.size ≥ 128 && p.count == 2 && n < 32 then continue
      -- Allow for the declaration, result tuple and installation of
      -- the final image. A short wrapper used twice often takes more
      -- lines than the original program, especially after joining lets.
      let valuesOnly := p.count == 2 && p.live.length == 2
      if valuesOnly && (occurs.foldl (fun total x => total+pairLines log x) 0) < 8 then continue
      let cost := if p.form == .payload then 0 else if p.live.isEmpty || valuesOnly then 1 else 2
      let short := p.count < 4 && p.form != .payload
      let reader := rescue || (p.count == 1 && !p.live.isEmpty) || pairedRead log p
      -- A single-result reader can use a few lines of previous
      -- savings if it removes a sufficiently frequent byte decode.
      if reader && (n < 12 || lines < 5 || (guardLines < 4 && n < 20)) then continue
      let creditNeeded := 6 - (p.count-cost) * (n-1)
      let pairExit := p.form == .payload && n == 2 && creditNeeded > 0 && p.inputs.length ≤ 2
      if short && (p.live.isEmpty || reader) then
        if n < minimumUses p.count || (p.count == 1 && lines < 4) then continue
      else if creditNeeded > 0 && (!pairExit || lines < creditNeeded) then continue
      if short && p.count == 3 && !p.live.isEmpty && lines < n+6 && compactUpdate log p.first then
        continue
      let frame := (log[p.first]?.join).any (·.frame.isSome)
      let credit := if frame && n < 16 then guardSaving log occurs p.count else 0
      if frame && ((n < 16 && credit < 2) || lines < p.count+4) then continue
      let gain := (n-1) * (family.weight + p.count)
      let overhead := ((if short || pairExit then 3 else 5)+p.inputs.length+p.live.length) * n + 8
      if gain ≤ overhead + 6 then continue
      let id := table.size
      let some f := function? log id p | continue
      -- A flag conversion may have been inlined into a buffer update.
      -- Converting that update to a call can add an argument binding.
      -- Require the same reuse as a short run before making a new
      -- straight-line declaration with boolean parameters.
      if n < minimumUses 3 && f.params.any (·.2 == .boolean) then continue
      -- A variable-address read has exactly the two-argument body already
      -- installed for literals. Its ordinary linear recipe checks that
      -- same declaration at every use, including the actual table lookup.
      let prior := if p.count == 1 && p.inputs.length == 1 && f == WordRead.declaration id then
          table.find? fun g => g == WordRead.declaration g.name
        else none
      let id := prior.map (·.name) |>.getD id
      if prior.isNone then table := table.push f
      saved := saved + (gain-overhead)
      guardLines := if reader then guardLines-4 else guardLines+credit
      lines := if reader then lines-(3+p.count) else if p.count == 1 then lines-4
        else if frame then lines-(p.count+4)
        else if pairExit then lines-creditNeeded
        else lines+((p.count-cost)*(n-1)-6)
      for offer in occurs do
        sites := sites.insert offer.first ⟨offer,id⟩
        for i in [offer.first:offer.first+offer.count] do busy := busy.set! i true
  return (number table sites saved,testFamilies log busy tests)

def collect (log : Log) : Plan := (collectWithTests log).1

def search (e : Expr) := collect (scan e)

end Search
end Decompiler.High.Outline
