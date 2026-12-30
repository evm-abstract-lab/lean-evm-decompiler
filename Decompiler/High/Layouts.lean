import EvmLang.Check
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

private def ends : Expr → Bool
  | .meter _ e | .bind _ _ _ e | .seq _ e => ends e
  | .apply n _ _ => ["revert", "invalid", "return", "stop", "evm.selfdestruct"].contains n
  | _ => false

private def literal? (e : Expr) : Option Nat := do
  let .literal v := bare e | none
  return (← v.numeric).toNat

/-- Only a value traced to the top four bytes of calldata can dispatch.
    Keep the path of the *comparison*, even for a materialized 0/1 result. -/
private inductive Route where
  | other
  | firstWord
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
  | .selector =>
    if name == "&" && n == 0xffffffff then .selector
    else if (name == "==" || name == "!=") && n < 2^32 then .test n (name == "==") path
    else .other
  | .test .. =>
    if n > 1 || (name != "==" && name != "!=") then .other
    else if (n == 0) == (name == "==") then invert v else v
  | _ => .other

private def route (env : Env Route) (path : Path) : Expr → Route
  | .var i => env[i]?.getD .other
  | .meter _ e => route env (0::path) e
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

private structure Entry where
  key : Nat
  comparison : Path
  body : Expr
  path : Path

/-- The last case in a dispatch chain may appear as an early-exit guard
    followed by the selected body. Require the other arm to end the frame. -/
private def guardCase (env : Env Route) (p : Path) : Expr → Option (Nat × Path)
  | .meter _ e => guardCase env (0::p) e
  | .branch c yes no => do
    let .test key positive loc := route env (0::p) c | none
    let .literal .unit := bare (if positive then yes else no) | none
    guard (ends (if positive then no else yes))
    return (key,loc)
  | _ => none

private def dispatch (env : Env Route) (p : Path) : Expr → List Entry
  | .meter _ e => dispatch env (0::p) e
  | .bind writable ns v body =>
    let next := match ns, writable with
      | [some id], false => env.insert id (route env (0::p) v)
      | _, _ => (ns.filterMap id).foldl (·.erase ·) env
    -- A shared return tail can put the entire dispatcher on the RHS
    -- of a binding. Do not count a materialized comparison twice.
    let inner := match bare v with
      | .branch _ a b =>
        if (literal? a).isSome && (literal? b).isSome then []
        else dispatch env (0::p) v
      | _ => []
    inner ++ dispatch next (1::p) body
  | .seq g body =>
    if let some (key,loc) := guardCase env (0::p) g then [⟨key,loc,body,1::p⟩]
    else dispatch env (1::p) body
  | .branch c yes no =>
    match route env (0::p) c with
    | .test k true loc => ⟨k,loc,yes,1::p⟩ :: dispatch env (2::p) no
    | .test k false loc => ⟨k,loc,no,2::p⟩ :: dispatch env (1::p) yes
    | _ => dispatch env (1::p) yes ++ dispatch env (2::p) no
  | _ => []

private inductive Source where
  | head (word : Nat)
  | field (word offset : Nat)
  | item (word stride : Nat)
  deriving BEq

private structure Narrow where
  bits : Option Nat := none
  boolean : Bool := false
  conflict : Bool := false

private def Narrow.note (n : Narrow) (width : Nat) : Narrow :=
  if width == 1 then {n with boolean := true, conflict := n.conflict || n.bits.isSome}
  else {n with
    bits := some width,
    conflict := n.conflict || n.boolean || n.bits.any (· != width)}

private def Narrow.candidate (n : Narrow) : String :=
  if n.conflict then "unknown" else if n.boolean then "bool" else
  match n.bits with
  | some 160 => "address"
  | some w => "uint" ++ toString w
  | none => "unknown"

private structure FieldRead where
  offset : Nat
  name : Option Nat
  hint : Narrow := {}
  nested : Option Nat := none

private structure Param where
  word : Nat
  name : Option Nat
  path : Path
  hint : Narrow := {}
  base : Option Nat := none
  fields : List FieldRead := []
  stride : Option Nat := none
  item : Narrow := {}
  bounds : Bool := false
  copied : Bool := false
  indexed : Bool := false
  lengthUse : Bool := false
  conflict : Bool := false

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
  | base (word offset : Nat)
  | member (word field delta : Nat)
  | count (word field stride : Nat)
  | memberEnd (word field stride : Nat)
  | scaled (root : Option Nat) (stride delta : Nat)
  | indexed (word stride : Nat)
  | beforeData (word stride : Nat)
  | endAt (word stride : Nat)
  | payload (word stride : Nat)
  | mem (id delta : Nat)
  | memAt (id stride : Nat) (root : Option Nat)
  | overwritten (id : Nat)
  | overlay
  | copyTo (id word stride : Nat)
  | memSlice (id stride : Nat)
  | shared
  deriving BEq, Inhabited

private structure Facts where
  params : Std.HashMap Nat Param := {}
  copies : Std.HashMap Nat (Nat × Nat) := {}
  fresh : Nat := 0

private abbrev Scan := StateM Facts

private def update (i : Nat) (f : Param → Param) : Scan Unit := do
  modify fun s =>
    match s.params[i]? with
    | none => s
    | some a => {s with params := s.params.insert i (f a)}

private def memberShape (i off stride : Nat) : Scan Unit :=
  update i fun a =>
    {a with fields := a.fields.map fun f =>
      if f.offset != off then f
      else if f.nested.any (· != stride) then {f with hint := {conflict := true}}
      else {f with nested := some stride}}

private def narrow (origin : Source) (w : Nat) : Scan Unit :=
  match origin with
  | .head i => update i fun a => {a with hint := a.hint.note w}
  | .field i off => update i fun a =>
    {a with fields := a.fields.map fun t =>
      if t.offset == off then {t with hint := t.hint.note w} else t}
  | .item i stride => update i fun a =>
    if a.stride == some stride then {a with item := a.item.note w} else a

private def head (word : Nat) (name : Option Nat) (path : Path) : Scan Value := do
  -- Do not emit a rounded byte offset in JSON or allocate an array with
  -- one slot per unobserved word for a sparse input.
  if 4 + word*32 ≥ 2^53 then return .unknown
  modify fun s => {s with params := s.params.insertIfNew word {word,name,path}}
  return .raw (.head word)

private def load (address : Value) (name : Option Nat) (path : Path) : Scan Value := do
  match address with
  | .num p =>
    if p % 32 == 4 then head ((p-4)/32) name path else return .unknown
  | .base i off =>
    if off % 32 != 0 || off ≥ 2^53 then return .unknown
    update i fun a => if a.fields.any (·.offset == off) then a else
      {a with fields := {offset := off,name} :: a.fields}
    return .raw (.field i off)
  | .member i off 0 => return .count i off 1
  | .indexed i stride =>
    update i fun a => if a.lengthRead.isSome then
      {(a.witness stride) with indexed := true} else a
    return .raw (.item i stride)
  | _ => return .unknown

private def addN (v : Value) (n : Nat) : Value :=
  let plus := fun k : Nat => (k + n) % EvmSemantics.UInt256.size
  match v with
  | .num x => .num (plus x)
  | .size sub => if n ≤ sub then .size (sub-n) else .unknown
  | .raw (.head i) => if n ≥ 4 then .base i (n-4) else if n == 0 then v else .unknown
  | .base i off => .base i (plus off)
  | .member i off p => .member i off (plus p)
  | .beforeData i k => if n == 32 then .endAt i k else .unknown
  | .mem id off => .mem id (plus off)
  | .scaled r stride off => .scaled r stride (plus off)
  | _ => if n == 0 then v else .unknown

private def scale (v : Value) (k : Nat) : Value :=
  if let .num n := v then .num (k*n % EvmSemantics.UInt256.size)
  else if k == 0 || k ≥ 2^53 || (k != 1 && k%32 != 0) then .unknown
  else
    match v with
    | .raw (.field i 0) => .scaled (some i) k 0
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
  | .base i off, .scaled root k delta | .scaled root k delta, .base i off =>
    if off + delta == 0 && root == some i then .beforeData i k
    else if off + delta != 32 then .unknown
    else if root == some i then .endAt i k
    else if root.isNone then .indexed i k
    else .unknown
  | .mem id off, .scaled root k delta | .scaled root k delta, .mem id off =>
    if off + delta == 32 then .memAt id k root else .unknown
  | _,_ => .unknown

private def extent (v : Value) (i : Nat) : Option Nat :=
  match v with
  | .raw (.field j 0) => if i == j then some 1 else none
  | .scaled (some j) k 0 => if i == j then some k else none
  | _ => none

private def window (xs pos count : Value) : Scan Value := do
  match xs,pos,count with
  | .data,.base i 32,n =>
    let some k := extent n i | return .unknown
    update i fun a => {(a.witness k) with copied := true}
    return .payload i k
  | .data,.member i off 32,.count j p k =>
    if i == j && off == p then memberShape i off k
    return .unknown
  | .shared,.memAt id k none,.num 32 => return .memSlice id k
  | .shared,.mem id 32,.num 32 => return .memSlice id 32
  | _,_,_ => return .unknown

private def mask (src : Source) (m : Nat) : Scan Value := do
  let w := Nat.log2 (m+1)
  if 0 < w && w < 256 && w%8 == 0 && m+1 == 2^w then narrow src w
  return .unknown

private def binary (name : String) (a b : Value) : Scan Value := do
  match name,a,b with
  | "+",x,y =>
    let result := plus x y
    if let .endAt i _ := result then update i fun a => {a with lengthUse := true}
    return result
  | "-",.size 0,.num n => return .size n
  | "-",.num x,.num y => return .num ((x + EvmSemantics.UInt256.size - y) % EvmSemantics.UInt256.size)
  | "*",.num k,x | "*",x,.num k => return scale x k
  | "<<",x,.num n => if n < 256 then return scale x (2^n) else return .num 0
  | "&",.raw src,.num n | "&",.num n,.raw src => mask src n
  | "==",.raw src,.num 0 | "==",.num 0,.raw src => return .zeroTest src
  | "==",.zeroTest src,.num 0 | "==",.num 0,.zeroTest src =>
    narrow src 1
    return .unknown
  | op,.endAt i k,.size 0 | op,.size 0,.endAt i k =>
    if ["<",">","<=",">=","evm.slt","evm.sgt"].contains op then
      update i fun a => {(a.witness k) with bounds := true}
    return .unknown
  | op,.memberEnd i off k,.size 0 | op,.size 0,.memberEnd i off k =>
    if ["<",">","<=",">=","evm.slt","evm.sgt"].contains op then memberShape i off k
    return .unknown
  | _,_,_ => return .unknown

private def operation (op : String) (fs : List Field) (args : List Value)
    (name : Option Nat) (path : Path) : Scan Value := do
  match op,fs,args with
  | "evm.calldatasize",[],[] => return .size 0
  | "evm.calldata",[],[] => return .data
  | "evm.calldataload",[],[v] => load v name path
  | "abi.head",[],[.num i] => head i name path
  | "abi.element",[],[p,i] | "abi.field",[],[p,i] => load (plus p (scale i 32)) name path
  | "bool.word",[],[v] => return v
  | "evm.iszero",[],[v] => binary "==" v (.num 0)
  | "cast",[.address],[.raw src] => narrow src 160; return .unknown
  | "cast",[.uint w],[.raw src] =>
    if 0 < w && w < 256 && w%8 == 0 then narrow src w
    return .unknown
  | "slice_zero_padded",[],[xs,p,k] | "slice",[],[xs,p,k] => window xs p k
  | "overlay",[],[.shared,.mem id 32,.payload i k] => return .copyTo id i k
  | "overlay",[],[.shared,.memAt id k (some i),_] =>
    -- The usual zero sentinel is placed exactly after the copied data.
    if (← get).copies[id]? == some (i,k) then return .overlay else return .overwritten id
  | "overlay",[],[.shared,.mem id _,_] | "overlay",[],[.shared,.memAt id _ _,_] =>
    return .overwritten id
  | "overlay",[],[.shared,_,_] => return .overlay
  | "unpack_bytes",[.uint 256],[v] =>
    if let .memSlice id k := v then
      if let some (i,stride) := (← get).copies[id]? then
        if stride == k then
          update i fun a => {a with indexed := true}
          return .raw (.item i k)
    let id := (← get).fresh
    modify fun s => {s with fresh := id+1}
    return .mem id 0
  | n,[],[a,b] => binary n a b
  | _,_,_ => return .unknown

private def assign (env : Env Value) (ns : List (Option Nat)) (vs : List Value) : Env Value :=
  let clean := (ns.filterMap id).foldl (·.erase ·) env
  (ns.zip vs).foldl (fun m (k,v) => k.elim m (fun i => m.insert i v)) clean

/-- Follow aliases through a merge only where both tuples retain the
    exact same source. Do not combine fields discovered on different arms. -/
private def aliases (env : Env Value) : Expr → List Value
  | .meter _ e | .seq _ e => aliases env e
  | .bind _ ns _ e => aliases (assign env ns []) e
  | .tuple es => es.map fun e =>
    match bare e with
    | .var i => env[i]?.getD .unknown
    | _ => .unknown
  | .var i => [env[i]?.getD .unknown]
  | _ => []

private def single : List Value → Value
  | [v] => v
  | _ => .unknown

private def forget (env : Env Value) (e : Expr) : Env Value :=
  if let .assign i _ := bare e then env.erase i else env

mutual
private def scan (env : Env Value) (path : Path) (target : Option Nat) (e : Expr) :
    Scan (List Value) := do
  match e with
  | .meter _ body => scan env (0::path) target body
  | .literal v => return [((v.numeric.map (Value.num ∘ EvmSemantics.UInt256.toNat)).getD .unknown)]
  | .var i => return [env[i]?.getD .unknown]
  | .buffer => return [.shared]
  | .tuple vs => arguments env path 0 vs
  | .bind _ ns v body =>
    let name := match ns with | [n] => n | _ => none
    let vs ← scan env (0::path) name v
    if let (some id,[.base i 0]) := (name,vs) then
      update i fun a => {a with base := a.base <|> some id}
    scan (assign env ns vs) (1::path) target body
  | .seq first body =>
    let _ ← scan env (0::path) none first
    scan (forget env first) (1::path) target body
  | .branch c yes no =>
    let cond := single (← scan env (0::path) none c)
    if literal? yes == some 1 && literal? no == some 0 then return [cond]
    if let .literal .unit := bare yes then return []
    if let .literal .unit := bare no then return []
    if let .exitLoop _ := bare yes then return ← scan env (2::path) target no
    if let .exitLoop _ := bare no then return ← scan env (1::path) target yes
    let a := aliases env yes
    let b := aliases env no
    return List.zipWith (fun x y => if x == y then x else .unknown) a b
  | .loop _ body =>
    -- Examine uses of the initial tuple, never propagate a loop-carried
    -- alias past an assignment or export it into the continuation.
    let _ ← scan env (0::path) none body
    return []
  | .setBuffer v =>
    let val := single (← scan env (0::path) none v)
    if let .copyTo id i k := val then
      modify fun s => {s with copies := s.copies.insert id (i,k)}
    else if let .overwritten id := val then
      modify fun s => {s with copies := s.copies.erase id}
    else if val == .overlay then pure ()
    else modify fun s => {s with copies := {}}
    return []
  | .apply op fs args =>
    let vs ← arguments env path 0 args
    return [← operation op fs vs target path]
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

private def combine (n m : Narrow) : Narrow :=
  if n.conflict || m.conflict then {conflict := true}
  else if m.boolean then n.note 1 else m.bits.elim n n.note

private def fieldCandidate (f : FieldRead) : String :=
  if f.hint.conflict then "unknown"
  else match f.nested with
    | none => f.hint.candidate
    | some 1 => "bytes"
    | some _ => "unknown[]"

private def fieldsJson (fs : List FieldRead) : Lean.Json := Lean.toJson <|
  (fs.mergeSort (·.offset ≤ ·.offset)).map fun f =>
    Lean.Json.mkObj [("offset", Lean.toJson f.offset), ("local", Lean.toJson f.name),
      ("candidate", Lean.toJson (fieldCandidate f)),
      ("bits", if f.hint.conflict then .null else Lean.toJson f.hint.bits)]

private abbrev Locations := Std.HashMap Path (Span × Span)

private def range (whereAt : Span × Span) : List (String × Lean.Json) :=
  [("start", Lean.toJson whereAt.1.first), ("end", Lean.toJson whereAt.1.past),
   ("readingStart", Lean.toJson whereAt.2.first), ("readingEnd", Lean.toJson whereAt.2.past)]

private def describe (loc : Locations) (a : Param) : Option Lean.Json := do
  let spans ← loc[a.path]?
  let isArray := a.lengthRead.isSome && a.stride.isSome && !a.conflict
  let isTuple := !isArray && !a.conflict && !a.lengthUse && a.fields.length ≥ 2
  let kind := if isArray then (if a.stride == some 1 then "bytes" else "array")
    else if isTuple then "tuple" else if a.fields.isEmpty then "word" else "unknown"
  let hint := if isArray && a.stride == some 32 then
      a.fields.foldl (fun n f => if f.offset ≥ 32 then combine n f.hint else n) a.item
    else if kind == "word" then a.hint else {}
  let candidate := match kind with
    | "word" => hint.candidate
    | "array" => hint.candidate ++ "[]"
    | _ => kind
  let evidence := [("head",true),("base",!a.fields.isEmpty),("length",isArray),
    ("bounds",a.bounds),("copy",a.copied),("index",a.indexed || (isArray && a.fields.any (·.offset ≥ 32))),("fields",isTuple),
    ("mask",hint.bits.isSome),("boolean",hint.boolean),("conflict",hint.conflict || a.conflict)]
  return Lean.Json.mkObj (range spans ++ [
    ("word", Lean.toJson a.word), ("offset", Lean.toJson (4+32*a.word)),
    ("local", Lean.toJson a.name), ("kind", Lean.toJson kind),
    ("candidate", Lean.toJson candidate), ("bits", if hint.conflict then .null else Lean.toJson hint.bits),
    ("base", if a.fields.isEmpty then .null else Lean.toJson a.base),
    ("length", if isArray then Lean.toJson (a.lengthRead.bind (·.name)) else .null),
    ("stride", if isArray then Lean.toJson a.stride else .null),
    ("fields", fieldsJson (if isTuple then a.fields else [])),
    ("evidence", Lean.toJson ((evidence.filter Prod.snd).map Prod.fst))])

private structure FunctionLayout where
  selector : Nat
  path : Path
  params : List Param

private def parameters (e : Entry) : FunctionLayout :=
  let (_,s) := (scan {} e.path none e.body).run {}
  ⟨e.key,e.comparison,s.params.values.mergeSort (·.word ≤ ·.word)⟩

private def render (loc : Locations) (f : FunctionLayout) : Option Lean.Json := do
  let spans ← loc[f.path]?
  let bytes := EvmSemantics.Data.Bytes.natToBytesPadded f.selector 4
  let selector := "0x" ++ String.ofList (hexChars bytes.data.toList)
  return Lean.Json.mkObj (range spans ++ [("selector",Lean.toJson selector),
    ("params", Lean.toJson (f.params.filterMap (describe loc)))])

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

/-- Project candidate layouts onto an existing pair of checked projections.
    Offsets always come from the two distinct spans of the same AST node. -/
def analyzeWithSpans (doc : Document) (formal reading : List Span) : Lean.Json :=
  let layouts := (dispatch {} [0] doc.body).map parameters
  let requests := layouts.flatMap fun f => f.path :: (f.params.map (·.path))
  let loc := positions requests formal reading
  Lean.toJson (layouts.filterMap (render loc))

/-- Standalone replay for a parsed document without cached positions. -/
def analyze (doc : Document) : Lean.Json :=
  let (formal,reading) := doc.projections
  analyzeWithSpans doc formal.spans reading.spans

end Decompiler.High.Layouts
