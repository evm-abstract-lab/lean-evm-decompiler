import EvmLang.Codec
import Decompiler.High.Coordinates
import Decompiler.High.LocalCensus

/-!
Kernel replay and coordinate projections retain the fixed expression
printer. For text alone, omit position tags as the tape is constructed.
The same inline decisions and ordered spellings reach both renderings.
All equalities refer to the pinned codec for arbitrary documents.
-/
namespace Decompiler.High.Emission
open EvmLang EvmLang.High
open private EvmLang.High.Tape EvmLang.High.Tape.chunk EvmLang.High.Tape.pair
  EvmLang.High.Tape.weight EvmLang.High.flattenWork
  EvmLang.High.flatten EvmLang.High.Document.plan EvmLang.High.Document.rawPieces
  EvmLang.High.printExpr EvmLang.High.printFunctions EvmLang.High.usesBuffer
  EvmLang.High.visibleText EvmLang.High.literal EvmLang.High.Plan EvmLang.High.Plan.pieces
  EvmLang.High.joinExpressions from EvmLang.Codec

/-- A right fold needs no auxiliary stack of unfinished left operands. -/
private def pieces : EvmLang.High.Tape → List Piece → List Piece
  | EvmLang.High.Tape.chunk items, rest => items ++ rest
  | EvmLang.High.Tape.pair left right, rest => pieces left (pieces right rest)

private theorem pieces_append (t : EvmLang.High.Tape) (l : List Piece) :
    pieces t l = pieces t [] ++ l := by
  induction t generalizing l with
  | chunk xs => simp [pieces]
  | pair a b f g => rw [pieces,pieces,f,g,f (pieces b []),List.append_assoc]

private theorem expand (t : EvmLang.High.Tape) (fuel : Nat)
    (rest : List EvmLang.High.Tape) (out : List Piece) :
    EvmLang.High.flattenWork (EvmLang.High.Tape.weight t + fuel) (t::rest) out =
      EvmLang.High.flattenWork fuel rest ((pieces t []).reverseAux out) := by
  induction t generalizing rest out fuel with
  | chunk items =>
    rw [EvmLang.High.Tape.weight,Nat.add_comm,EvmLang.High.flattenWork,pieces,List.append_nil]
  | pair left right ih jh =>
    rw [EvmLang.High.Tape.weight,Nat.add_right_comm,Nat.add_assoc _ _ fuel,
        EvmLang.High.flattenWork,ih,jh,pieces]
    rw [pieces_append left (pieces right [])]
    simp [List.reverseAux_eq]

private theorem pieces_eq (t : EvmLang.High.Tape) : EvmLang.High.flatten t = pieces t [] := by
  have h := expand t 0 [] []
  simpa [EvmLang.High.flatten,EvmLang.High.flattenWork,List.reverseAux_eq] using h

/-- Walk right before left and prepend chunks in their original order.
    The structural weight is used only for termination. No runtime call
    to weight or final reversal is needed. -/
private def weight : List EvmLang.High.Tape → Nat
  | [] => 0
  | x::xs => EvmLang.High.Tape.weight x + weight xs

private def visit : List EvmLang.High.Tape → List Piece → List Piece
  | [], out => out
  | EvmLang.High.Tape.chunk items::rest, out => visit rest (items ++ out)
  | EvmLang.High.Tape.pair a b::rest, out => visit (b::a::rest) out
termination_by stack _ => weight stack
decreasing_by all_goals simp only [weight,EvmLang.High.Tape.weight] <;> omega

private theorem visit_cons (x : EvmLang.High.Tape) (xs : List EvmLang.High.Tape) (out : List Piece) :
    visit (x::xs) out = visit xs (pieces x out) := by
  induction x generalizing xs out with
  | chunk items => rw [visit,pieces]
  | pair a b ih jh => rw [visit,jh,ih,pieces]

/-- Share the codec's two-digit spellings across all code images. -/
private def byteHex := Array.ofFn fun i : Fin 256 =>
  String.ofList (hexChars [UInt8.ofNat i])

@[inline] private def appendHex (s : String) (b : UInt8) : String :=
  s ++ byteHex[b.toNat]'(by simpa [byteHex] using b.toNat_lt)

private theorem appendHex_eq (bs : List UInt8) (s : String) :
    bs.foldl appendHex s = s ++ String.ofList (hexChars bs) := by
  induction bs generalizing s with
  | nil => simp [hexChars]
  | cons b bs ih =>
    have pair : hexChars (b::bs) = hexChars [b] ++ hexChars bs := rfl
    rw [List.foldl_cons,ih,pair,String.ofList_append]
    simp [appendHex,byteHex,String.append_assoc]

/-- Write the hidden code literal directly into the header, avoiding a
    character list and intermediate strings as large as the code image. -/
private def writePrologue (d : Document) : String :=
  let start := headerFor d.entryGas ++ "\n"
  if d.code.isEmpty then start
  else d.code.foldl appendHex (start ++ "@code(hex\"") ++ "\")\n"

/-- Kernel replay can spell the code image without reducing the hex lookup table. -/
private def prologue (d : Document) : String :=
  headerFor d.entryGas ++ "\n" ++
    (if d.code.isEmpty then "" else "@code(" ++ EvmLang.High.literal (.bytes d.code) ++ ")\n")

@[csimp] private theorem prologue_eq : prologue = writePrologue := by
  funext d
  symm
  simp only [prologue,writePrologue]
  split
  · simp
  · rw [appendHex_eq,EvmLang.High.literal]
    simp only [show "@code(hex\"" = "@code(" ++ "hex\"" from rfl,
      show "\")\n" = "\"" ++ ")\n" from rfl,String.append_assoc]

private def assemble (d : Document) (functions body : EvmLang.High.Tape) :=
  let start := if EvmLang.High.usesBuffer d.body || d.functions.any (fun f => EvmLang.High.usesBuffer f.body)
    then EvmLang.High.visibleText "mut buffer = hex\"\";\n" else EvmLang.High.Tape.chunk []
  EvmLang.High.Tape.pair (EvmLang.High.Tape.pair
    (EvmLang.High.Tape.pair (EvmLang.High.Tape.chunk [.hidden (prologue d)])
      functions) start) body

private def tape (d : Document) :=
  assemble d (EvmLang.High.printFunctions 1 d.functions) (EvmLang.High.printExpr [0] "" false d.body)

private def plan (d : Document) :=
  EvmLang.High.joinExpressions (pieces (tape d) []) (LocalCensus.candidates d)

private theorem plan_eq (d : Document) : plan d = EvmLang.High.Document.plan d := by
  rw [plan,← pieces_eq,LocalCensus.candidates_eq]
  rfl

private def schedule (d : Document) :=
  EvmLang.High.joinExpressions (visit [tape d] []) (LocalCensus.candidates d)

open private EvmLang.High.Expression EvmLang.High.Expression.mk EvmLang.High.Expression.name
  EvmLang.High.Expression.offsets EvmLang.High.Expression.text EvmLang.High.Plan.mk
  EvmLang.High.localName from EvmLang.Codec

private abbrev binder := EvmLang.High.Expression.name
private abbrev written := EvmLang.High.Expression.text
private abbrev positions := EvmLang.High.Expression.offsets
private abbrev captureExpr := EvmLang.High.Expression.mk

private abbrev InlineCursor := Nat × Nat × List Piece × Array Nat ×
  Option EvmLang.High.Expression × Option EvmLang.High.Expression

/-- One iteration in the fixed codec. The identity below checks this
    definition against the imported loop by definitional equality. -/
private def advance (census : Array Inline.Info) (item : Piece) (q : InlineCursor) :
    Id (ForInStep InlineCursor) := do
  let mut index := q.1
  let mut offset := q.2.1
  let mut out := q.2.2.1
  let mut starts := q.2.2.2.1
  let mut pending := q.2.2.2.2.1
  let mut capture := q.2.2.2.2.2
  match item with
  | .skipBinders n => index := index + n
  | .binder original =>
    let info := census[index]?.getD default
    index := index+1
    if let some n := info.name then
      if info.count == 1 && capture.isNone && pending.all (fun e =>
          binder e != n && (written e).utf8ByteSize ≤ 52 && (positions e).length < 4) then
        capture := some (captureExpr n "" [(starts.size,0)])
        out := .save starts.size ("@inline " ++ EvmLang.High.localName n ++ " = ") :: out
        starts := starts.push 0
        return .yield (index,offset,out,starts,pending,capture)
    out := .visible original :: out
    offset := offset + original.utf8ByteSize
  | .delimiter text =>
    if let some rhs := capture then
      pending := some rhs
      capture := none
      out := .restore text :: out
    else
      out := .visible text :: out
      offset := offset + text.utf8ByteSize
  | .visible text =>
    if let some rhs := capture then
      capture := some (captureExpr (binder rhs) (written rhs ++ text) (positions rhs))
      out := .split text "" text.utf8ByteSize :: out
    else
      out := item :: out
      offset := offset + text.utf8ByteSize
  | .reference n =>
    let name := EvmLang.High.localName n
    let use := pending.filter (fun e => binder e == n)
    let formal := if use.isSome then "@use(" ++ name ++ ")" else name
    let text := (use.map written).getD name
    if let some rhs := capture then
      let nested := (use.map positions).getD []
      let offsets := positions rhs ++ nested.map (fun (i,k) => (i,(written rhs).utf8ByteSize+k))
      capture := some (captureExpr (binder rhs) (written rhs ++ text) offsets)
      out := .split formal "" text.utf8ByteSize :: out
    else
      if let some e := use then
        for (i,k) in positions e do starts := starts.set! i (offset+k)
      out := .split formal text text.utf8ByteSize :: out
      offset := offset + text.utf8ByteSize
    if use.isSome then pending := none
  | _ => out := item :: out
  return .yield (index,offset,out,starts,pending,capture)

private def initial : InlineCursor := (0,0,[],#[],none,none)

private def finishPlan (q : InlineCursor) :=
  EvmLang.High.Plan.mk q.2.2.1.reverse q.2.2.2.1

private theorem peel (ps : List Piece) (census : Array Inline.Info) :
    EvmLang.High.joinExpressions ps census =
      finishPlan ((forIn (m := Id) ps initial (advance census)).run) := rfl

/-- A text client only needs the number of nested binder offsets. -/
private structure Draft where
  name : Nat
  text : String
  depth : Nat

private def summarize (e : EvmLang.High.Expression) : Draft :=
  ⟨binder e,written e,(positions e).length⟩

private structure State where
  index : Nat := 0
  file : String := ""
  display : String := ""
  pending : Option Draft := none
  capture : Option Draft := none

private def output (raw : List Piece) (formal : Bool) :=
  String.join (raw.reverse.map (Piece.text formal))

private def view (full : Bool) (s : InlineCursor) : State :=
  ⟨s.1,output s.2.2.1 true,if full then "" else output s.2.2.1 false,
   s.2.2.2.2.1.map summarize,s.2.2.2.2.2.map summarize⟩

@[inline] private def add (full : Bool) (s : State) (file display : String) : State :=
  {s with file := s.file ++ file, display := if full then "" else s.display ++ display}

/-- Cache a prefix of the codec's unbounded range of local names.
    The cache size is only a performance choice. -/
private def localNames := Array.ofFn fun i : Fin 256 => EvmLang.High.localName i.val

@[inline] private def cachedName (n : Nat) : String :=
  if h : n < 256 then localNames[n]'(by simpa [localNames] using h)
  else EvmLang.High.localName n

private def localText := EvmLang.High.localName

@[csimp] private theorem localText_eq : localText = cachedName := by
  funext n
  unfold cachedName
  split <;> simp [localNames,localText]

@[inline] private def emit (census : Array Inline.Info) (full : Bool) (s : State) (item : Piece) : State :=
  match item with
  | .skipBinders n => {s with index := s.index+n}
  | .binder original => Id.run do
    let info := census[s.index]?.getD default
    let next := {s with index := s.index+1}
    if let some n := info.name then
      if info.count == 1 && s.capture.isNone && s.pending.all (fun e =>
          e.name != n && e.text.utf8ByteSize ≤ 52 && e.depth < 4) then
        return add full {next with capture := some ⟨n,"",1⟩} ("@inline " ++ localText n ++ " = ") ""
    return add full next original original
  | .delimiter text =>
    match s.capture with
    | some rhs => add full {s with pending := some rhs,capture := none} text ""
    | none => add full s text text
  | .visible text =>
    match s.capture with
    | some rhs => add full {s with capture := some {rhs with text := rhs.text ++ text}} text ""
    | none => add full s text text
  | .reference n =>
    let name := localText n
    let use := s.pending.filter (·.name == n)
    let formal := if use.isSome then "@use(" ++ name ++ ")" else name
    let text := (use.map (·.text)).getD name
    let s := if use.isSome then {s with pending := none} else s
    match s.capture with
    | some rhs =>
      let value := {rhs with text := rhs.text ++ text,depth := rhs.depth+(use.map (·.depth)).getD 0}
      add full {s with capture := some value} formal ""
    | none => add full s formal text
  | .enter _ | .leave _ | .focus => s
  | item => add full s (item.text true) (item.text false)

private theorem output_cons (p : Piece) (ps : List Piece) (f : Bool) :
    output (p::ps) f = output ps f ++ p.text f := by
  simp [output,List.reverse_cons,String.join_append]

private theorem step_eq (census : Array Inline.Info) (full : Bool) (s : InlineCursor) (item : Piece) :
    ∃ t, advance census item s = .yield t ∧ view full t = emit census full (view full s) item := by
  rcases s with ⟨i,k,out,vs,p,c⟩
  cases item <;> try
    exact ⟨_,rfl,by cases full <;> simp [emit,view,add,output_cons,Piece.text]⟩
  case visible text =>
    cases c <;> exact ⟨_,rfl,by cases full <;> simp [emit,view,add,output_cons,Piece.text,summarize]⟩
  case delimiter text =>
    cases c <;> exact ⟨_,rfl,by cases full <;> simp [emit,view,add,output_cons,Piece.text,summarize]⟩
  case binder original =>
    cases name : (census[i]?.getD default).name with
    | none =>
      simp only [advance,name,pure]
      exact ⟨_,rfl,by cases full <;> simp [emit,view,add,output_cons,Piece.text,name]⟩
    | some n =>
      cases p <;> cases c <;>
        simp only [advance, name, pure, Option.isNone_some, Option.isNone_none, Option.all_some,
          Option.all_none, Bool.and_true, Bool.and_false, ite_false, Bool.false_eq_true]
      all_goals try split
      all_goals
        refine ⟨_,rfl,?_⟩
        cases full <;> simp_all [emit,view,add,output_cons,Piece.text,summarize,Id.run,pure,localText] <;> rfl
  case reference n =>
    cases p with
    | none =>
      cases c <;> exact ⟨_,rfl,by cases full <;>
        simp [emit,view,add,output_cons,Piece.text,localText,summarize]⟩
    | some expr =>
      cases c <;> cases same : (binder expr == n) <;>
        simp only [advance, Option.filter, same, Bool.false_eq_true, ite_false, ite_true, pure,
          Option.isSome_some, Option.isSome_none, Option.map_some, Option.map_none,
          Option.getD_some, Option.getD_none]
      all_goals
        refine ⟨_,rfl,?_⟩
        cases full <;> simp [emit,view,add,output_cons,Piece.text,localText,summarize,
          Option.filter,same,positions,captureExpr]

private theorem loop_eq (census : Array Inline.Info) (full : Bool) (ps : List Piece) (s : InlineCursor) :
    view full ((forIn (m := Id) ps s (advance census)).run) =
      ps.foldl (emit census full) (view full s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨t,ok,same⟩ := step_eq census full s p
    rw [List.forIn_cons,List.foldl_cons,ok,← same]
    exact ih t

/-- Pass the current node separately and keep only the unvisited right
    operands on the stack. The structural weight is erased. -/
private def descend (census : Array Inline.Info) (full : Bool) :
    EvmLang.High.Tape → List EvmLang.High.Tape → State → State
  | EvmLang.High.Tape.chunk items, rest, s =>
    let next := items.foldl (emit census full) s
    match rest with
    | [] => next
    | t::ts => descend census full t ts next
  | EvmLang.High.Tape.pair a b, rest, s => descend census full a (b::rest) s
termination_by t stack _ => EvmLang.High.Tape.weight t + weight stack
decreasing_by all_goals simp only [weight,EvmLang.High.Tape.weight] <;> omega

private def resume (census : Array Inline.Info) (full : Bool) :
    List EvmLang.High.Tape → State → State
  | [], s => s
  | t::ts, s => descend census full t ts s

private theorem descend_eq (census : Array Inline.Info) (full : Bool) (t : EvmLang.High.Tape)
    (rest : List EvmLang.High.Tape) (s : State) :
    descend census full t rest s =
      resume census full rest ((pieces t []).foldl (emit census full) s) := by
  induction t generalizing rest s with
  | chunk items => cases rest <;> rw [descend,pieces,List.append_nil,resume]
  | pair a b ih jh =>
    rw [descend,ih,resume,jh,pieces,pieces_append a (pieces b []),List.foldl_append]

/-- Kernel replay uses structural recursion over the tape and a list fold.
    Both traversals use the same lexical census and text emitter. -/
def texts (d : Document) (full : Bool) : String × String :=
  let s := (pieces (tape d) []).foldl (emit (LocalCensus.candidates d) full) {}
  (s.file,if full then s.file else s.display)

theorem texts_spec (d : Document) (full : Bool) : texts d full = d.texts full := by
  let ps := pieces (tape d) []
  let census := LocalCensus.candidates d
  let result := ((forIn (m := Id) ps initial (advance census)).run)
  have same : EvmLang.High.Document.plan d = finishPlan result :=
    (plan_eq d).symm.trans (peel ps census)
  have eq : ps.foldl (emit census full) {} = view full result := by
    rw [show ({} : State) = view full initial by cases full <;> rfl]
    exact (loop_eq census full ps initial).symm
  unfold texts Document.texts EvmLang.High.Document.rawPieces
  rw [eq,same]
  cases full <;> rfl

theorem pretty_texts (d : Document) (full : Bool) : d.pretty = (texts d full).1 := by
  rw [texts_spec,Document.texts_eq]

private theorem emitted (census : Array Inline.Info) (state : State) (item : Piece) :
    ∃ tail : String, State.file (emit census true state item) = State.file state ++ tail := by
  cases item <;> simp only [emit,add,Id.run] <;>
    repeat' first | exact ⟨_,rfl⟩ | split
  all_goals exact ⟨"", by simp⟩

private theorem emitted_rest (census : Array Inline.Info) (s : State) (ps : List Piece) :
    ∃ tail : String, State.file (ps.foldl (emit census true) s) = State.file s ++ tail := by
  induction ps generalizing s with
  | nil => exact ⟨"",by simp⟩
  | cons p ps ih =>
    obtain ⟨u,hu⟩ := emitted census s p
    obtain ⟨v,hv⟩ := ih (emit census true s p)
    exact ⟨u ++ v, by rw [List.foldl_cons,hv,hu,String.append_assoc]⟩

private theorem from_start (census : Array Inline.Info) (s : State) (ps : List Piece)
    (start : String) (h : State.file s = start) :
    ∃ tail : String, State.file (ps.foldl (emit census true) s) = start ++ tail := by
  rw [← h]
  exact emitted_rest census s ps

/-- The canonical file begins with its own source label. The text
    emitter can add spelling and local names after this first piece,
    but no later operation edits previously emitted bytes. -/
theorem pretty_starts_code (d : Document) (present : d.code.isEmpty = false) :
    ∃ tail : String, d.pretty =
      (headerFor d.entryGas ++ "\n@code(hex\"" ++ String.ofList (hexChars d.code) ++ "\")\n") ++ tail := by
  rw [pretty_texts d true]
  simp only [texts,tape,assemble,pieces,List.singleton_append,List.foldl_cons]
  apply from_start
  simp [emit,add,prologue,present,EvmLang.High.literal,String.append_assoc,Piece.text]
  rw [← String.append_assoc,← String.append_assoc]
  rfl

open private EvmLang.High.chargeText EvmLang.High.fee EvmLang.High.operand
  EvmLang.High.printArgs EvmLang.High.intercalate EvmLang.High.primitive
  EvmLang.High.deeperIndent EvmLang.High.brace EvmLang.High.infixTape EvmLang.High.application
  EvmLang.High.isBlock EvmLang.High.arm EvmLang.High.elseIf
  EvmLang.High.frameTape? EvmLang.High.tupleRange? EvmLang.High.cursor? EvmLang.High.asciiPiece?
  EvmLang.High.bindNames EvmLang.High.transfer? EvmLang.High.kindName EvmLang.High.resultType
  EvmLang.High.funName EvmLang.High.instAppendTape from EvmLang.Codec
attribute [local instance] EvmLang.High.instAppendTape
private abbrev Tape := EvmLang.High.Tape

/-- These numeric spellings recur across fees and operands. -/
private def amount : Nat → String
  | 3 => "3" | 2 => "2" | 1 => "1" | 8 => "8" | 10 => "10"
  | 0 => "0" | 32 => "32" | 64 => "64" | n => n.repr

private theorem amount_eq (n : Nat) : amount n = n.repr := by
  unfold amount
  split <;> rfl

open private EvmLang.hexHi EvmLang.hexLo from EvmLang.Hex

/-- Consume one byte per recursive call. The leading byte uses the
    unpadded spelling, including the case of a single hex digit. -/
private def hexWord (n : Nat) : String :=
  if n < 256 then String.ofList ('0' :: 'x' :: Nat.toDigits 16 n)
  else appendHex (hexWord (n >>> 8)) (UInt8.ofNat n)
termination_by n
decreasing_by rw [Nat.shiftRight_eq_div_pow,show 2^8 = 256 by rfl]; omega

private theorem hexWord_eq (n : Nat) :
    hexWord n = String.ofList ('0' :: 'x' :: Nat.toDigits 16 n) := by
  rw [hexWord]
  split
  · rfl
  · have h : Nat.toDigits 16 n = Nat.toDigits 16 (n/256) ++ hexChars [UInt8.ofNat n] := by
      rw [Nat.toDigits_of_base_le (by decide) (by omega : 16 ≤ n),
        Nat.toDigits_of_base_le (by decide) (by omega : 16 ≤ n/16)]
      simp only [hexChars,EvmLang.hexHi,EvmLang.hexLo,show (UInt8.ofNat n).toNat = n % 256 by rfl,
        List.append_assoc,List.singleton_append]
      rw [show n/16/16 = n/256 by omega,show n/16%16 = n%256/16 by omega,
        show n%256%16 = n%16 by omega]
    rw [Nat.shiftRight_eq_div_pow,show 2^8 = 256 by rfl,hexWord_eq,h]
    change _ = String.ofList (('0' :: 'x' :: Nat.toDigits 16 (n/256)) ++ hexChars [UInt8.ofNat n])
    rw [String.ofList_append]
    exact appendHex_eq [UInt8.ofNat n] _
termination_by n
decreasing_by omega

private def literal : Scalar → String
  | .uint n => if n.toNat < 65536 then amount n.toNat else hexWord n.toNat
  | .bytes bs => bs.foldl appendHex "hex\"" ++ "\""
  | v => EvmLang.High.literal v

private theorem literal_eq (v : Scalar) : literal v = EvmLang.High.literal v := by
  unfold literal
  split
  · rw [amount_eq,hexWord_eq]; rfl
  · rw [appendHex_eq]; rfl
  · rfl

private def bindNames : List (Option Nat) → String
  | [some n] => localText n
  | [none] => "_"
  | ns => EvmLang.High.bindNames ns

private theorem bindNames_eq (ns : List (Option Nat)) : bindNames ns = EvmLang.High.bindNames ns := by
  unfold bindNames
  split <;> rfl

private def operand : Operand → String
  | .const n => amount n
  | .var n => localText n

private theorem operand_eq (x : Operand) : operand x = EvmLang.High.operand x := by
  cases x <;> first | rfl | exact amount_eq _

/-- Append common charges directly, so a memory charge needs no list
    of operand strings and no intermediate string of its own. -/
@[inline] private def writeFee (s : String) : Fee → String
  | .fixed n => s ++ amount n
  | .memory base p n cost =>
    s ++ "memory(" ++ amount base ++ ", " ++ operand p ++ ", " ++ operand n ++ ", " ++ amount cost ++ ")"
  | f => s ++ EvmLang.High.fee f

private theorem writeFee_eq (s : String) (x : Fee) : writeFee s x = s ++ EvmLang.High.fee x := by
  unfold writeFee
  split
  · rw [amount_eq]; rfl
  · simp only [amount_eq,operand_eq,EvmLang.High.fee,String.intercalate_cons_cons,
      String.intercalate_singleton,String.append_assoc]
  · rfl

@[inline] private def nextFee (s : String) (f : Fee) := writeFee (s ++ ", ") f

private theorem nextFee_eq (x : Fee) (xs : List Fee) (s : String) :
    xs.foldl nextFee (writeFee s x) =
      s ++ String.intercalate ", " ((x::xs).map EvmLang.High.fee) := by
  induction xs generalizing x s with
  | nil => simp [writeFee_eq]
  | cons y ys ih =>
    rw [List.foldl_cons,nextFee,ih]
    simp [writeFee_eq,String.intercalate_cons_cons,String.append_assoc]

private def charge : List Fee → String
  | [] => "@gas() "
  | x::xs => xs.foldl nextFee (writeFee "@gas(" x) ++ ") "

private theorem charge_eq (xs : List Fee) : charge xs = EvmLang.High.chargeText xs := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [charge,nextFee_eq,EvmLang.High.chargeText]

/-- Only the text client may ignore the coordinates. Keep every binder,
    capture delimiter, inline reference, and hidden spelling. -/
private def keep : Piece → Bool
  | .enter _ | .leave _ => false
  | _ => true

private def content (t : Tape) := (pieces t []).filter keep

private theorem content_pair (a b : Tape) : content (a ++ b) = content a ++ content b := by
  change content (EvmLang.High.Tape.pair a b) = _
  rw [content,pieces,pieces_append a (pieces b []),List.filter_append]
  rfl

private theorem content_chunk (items : List Piece) :
    content (EvmLang.High.Tape.chunk items) = items.filter keep := by
  simp [content,pieces]

private theorem fold_keep (census : Array Inline.Info) (full : Bool) (ps : List Piece) (s : State) :
    (ps.filter keep).foldl (emit census full) s = ps.foldl (emit census full) s := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.filter_cons,keep,ite_true,Bool.false_eq_true,
      ite_false,List.foldl_cons,ih] <;> rfl

private theorem content_mark (path : Path) (t : Tape) :
    content (EvmLang.High.Tape.chunk [.enter path] ++ t ++ EvmLang.High.Tape.chunk [.leave path]) =
      content t := by
  simp [content_pair,content_chunk,keep]

/-- Applications can depend on arity. Preserve each argument separately,
    including those that print no text. -/
private inductive Aligned : List Tape → List Tape → Prop
  | nil : Aligned [] []
  | cons {a b : Tape} {xs ys : List Tape} :
    content a = content b → Aligned xs ys → Aligned (a::xs) (b::ys)

private theorem foldAligned {xs ys : List Tape} (h : Aligned xs ys) (sep a b : Tape)
    (same : content a = content b) :
    content (xs.foldl (fun out t => out ++ sep ++ t) a) =
      content (ys.foldl (fun out t => out ++ sep ++ t) b) := by
  induction h generalizing a b with
  | nil => exact same
  | cons first _ ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    simp only [content_pair,same,first]

private theorem applicationAligned {xs ys : List Tape} (h : Aligned xs ys) (name : String) :
    content (EvmLang.High.application name xs) = content (EvmLang.High.application name ys) := by
  cases h with
  | nil => rfl
  | cons first rest =>
    simp only [EvmLang.High.application,EvmLang.High.intercalate,content_pair,
      foldAligned rest _ _ _ first]

private theorem primitiveAligned {xs ys : List Tape} (h : Aligned xs ys)
    (name : String) (fs : List Field) :
    content (EvmLang.High.primitive name fs xs) = content (EvmLang.High.primitive name fs ys) := by
  have call := applicationAligned h
  cases fs with
  | cons => exact call _
  | nil =>
    cases h with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil =>
        rw [EvmLang.High.primitive,EvmLang.High.primitive]
        split
        · simp only [content_pair,first]
        · exact call _
      | cons second tail =>
        cases tail with
        | nil =>
          rw [EvmLang.High.primitive,EvmLang.High.primitive]
          split
          · simp only [EvmLang.High.infixTape,content_pair,first,second]
          · exact call _
        | cons => exact call _

@[inline] private def visible (s : String) := EvmLang.High.Tape.chunk [.visible s]

private theorem visible_eq : visible = EvmLang.High.visibleText := rfl

/- Text-only traversal. Retain the codec's layout rules and use the original
   frame, cursor, range and quoted-message printers. These helpers still
   receive their exact paths. Ordinary expressions need no position tags. -/
mutual
private def compact (path : Path) (indent : String) (single : Bool) (e : Expr)
    (carried : Nat := 0) : Tape :=
  match e with
  | .literal v => visible (literal v)
  | .var n => EvmLang.High.Tape.chunk [.reference n]
  | .buffer => visible "buffer"
  | .setBuffer value => visible "buffer = " ++ compact (0::path) indent true value
  | .bind mutable names value body =>
    let inside := if single then EvmLang.High.deeperIndent indent else indent
    let block : Tape :=
      if let some frame := EvmLang.High.frameTape? path (.bind mutable names value body) then frame
      else
        EvmLang.High.Tape.chunk [.binder ((if mutable then "mut " else "let ") ++ bindNames names ++ " = ")] ++
          compact (0::path) inside true value ++ EvmLang.High.Tape.chunk [.delimiter (";\n" ++ inside)] ++
          compact (1::path) inside false body
    if single then EvmLang.High.brace indent block else block
  | .assign n value =>
    visible (localText n ++ " = ") ++ compact (0::path) indent true value
  | .seq a b =>
    let inside := if single then EvmLang.High.deeperIndent indent else indent
    let block : Tape :=
      let target := 0::path
      let rest := visible (";\n" ++ inside)
      if carried > 0 then
        visible "" ++ compact (1::path) inside false b (carried-1)
      else if let some (label,size) := EvmLang.High.transfer? a b then
        visible label ++ rest ++ compact (1::path) inside false b (size-1)
      else compact target inside true a ++ rest ++ compact (1::path) inside false b
    if single then EvmLang.High.brace indent block else block
  | .tuple xs =>
    if let some range := EvmLang.High.tupleRange? path xs then range
    else
      let args := compactArgs path 0 indent false xs
      EvmLang.High.application (if xs.length < 2 then "tuple" else "") args
  | .branch cond yes no =>
    let deeper := EvmLang.High.deeperIndent indent
    let condition := compact (0::path) indent true cond ++ visible " "
    match yes,no with
    | .literal .unit,_ =>
      visible "unless " ++ condition ++ EvmLang.High.arm indent no (compact (2::path) deeper false no)
    | _,.literal .unit =>
      visible "if " ++ condition ++ EvmLang.High.arm indent yes (compact (1::path) deeper false yes)
    | _,_ =>
      visible "if " ++ condition ++ EvmLang.High.brace indent (compact (1::path) deeper false yes) ++
        visible " else " ++ (if EvmLang.High.elseIf no then compact (2::path) indent true no
          else EvmLang.High.brace indent (compact (2::path) deeper false no))
  | .andThen a b =>
    EvmLang.High.infixTape "&&" (compact (0::path) indent true a) (compact (1::path) indent true b)
  | .orElse a b =>
    EvmLang.High.infixTape "||" (compact (0::path) indent true a) (compact (1::path) indent true b)
  | .loop ks body =>
    EvmLang.High.Tape.chunk [.visible "loop", EvmLang.High.resultType ks, .visible " "] ++
      EvmLang.High.brace indent (compact (0::path) (EvmLang.High.deeperIndent indent) false body)
  | .whileDo cond body =>
    visible "while " ++ compact (0::path) indent true cond ++
      visible " " ++ EvmLang.High.brace indent (compact (1::path) (EvmLang.High.deeperIndent indent) false body)
  | .forIn i count body =>
    visible ("for " ++ localText i ++ " in 0..<") ++ compact (0::path) indent true count ++
      visible " " ++ EvmLang.High.brace indent (compact (1::path) (EvmLang.High.deeperIndent indent) false body)
  | .exitLoop value => visible "break " ++ compact (0::path) indent true value
  | .nextIter => visible "continue"
  | .builder n initial body =>
    visible ("build_bytes " ++ localText n ++ " = ") ++ compact (0::path) indent true initial ++
      visible " " ++ EvmLang.High.brace indent (compact (1::path) (EvmLang.High.deeperIndent indent) false body)
  | .apply name fields args =>
    let message := name == "abi.error_words_window" || name == "abi.error_copy_window"
    if let some t := EvmLang.High.cursor? path name fields args then t
    else EvmLang.High.primitive name fields (compactArgs path 0 indent message args)
  | .invoke n args => EvmLang.High.application (EvmLang.High.funName n) (compactArgs path 0 indent false args)
  | .meter fees body =>
    EvmLang.High.Tape.chunk [.hidden (charge fees)] ++ compact (0::path) indent true body
termination_by structural e

private def compactArgs (path : Path) (i : Nat) (indent : String) (message : Bool) : List Expr → List Tape
  | [] => []
  | x::xs =>
    let quoted := if message && i == 2 then EvmLang.High.asciiPiece? (i::path) x else none
    let value := match quoted with
      | some t => t
      | none => compact (i::path) indent true x
    value :: compactArgs path (i+1) indent message xs
termination_by structural xs => xs
end

private def compactFunctions (index : Nat) : List Func → Tape
  | [] => EvmLang.High.Tape.chunk []
  | f::fs =>
    let params := f.params.map fun (n, k) => localText n ++ ": " ++ EvmLang.High.kindName k
    let head := "fn " ++ EvmLang.High.funName f.name ++ "(" ++ String.intercalate ", " params ++ ")"
    EvmLang.High.Tape.chunk [.visible head,EvmLang.High.resultType f.result,.visible " "] ++
      EvmLang.High.brace "" (compact [index] "  " false f.body) ++ visible "\n\n" ++
      compactFunctions (index+1) fs

mutual
private theorem compact_eq (path : Path) (parent : String) (single : Bool) (e : Expr)
    (carried : Nat) :
    content (compact path parent single e carried) =
      content (EvmLang.High.printExpr path parent single e carried) := by
  unfold compact EvmLang.High.printExpr
  cases e
  all_goals try simp only [content_mark]
  all_goals try simp only [EvmLang.High.isBlock,Bool.and_true,Bool.and_false,
      Bool.false_eq_true,ite_false,content_pair,EvmLang.High.brace,EvmLang.High.infixTape,
      charge_eq,literal_eq,localText,visible_eq,compact_eq]
  case invoke => exact applicationAligned (compactArgs_eq ..) _
  case tuple xs =>
    cases EvmLang.High.tupleRange? path xs with
    | some => rfl
    | none => exact applicationAligned (compactArgs_eq ..) _
  case apply name fs xs =>
    cases EvmLang.High.cursor? path name fs xs with
    | some => rfl
    | none => exact primitiveAligned (compactArgs_eq ..) _ _
  case bind m ns v b =>
    cases single <;> cases EvmLang.High.frameTape? path (.bind m ns v b) <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,content_pair,bindNames_eq,compact_eq]
  case seq a b =>
    cases single <;> simp only [Bool.false_eq_true,ite_false,ite_true,content_pair] <;> split
    all_goals try cases EvmLang.High.transfer? a b
    all_goals simp [content_pair,compact_eq,EvmLang.High.visibleText,content_chunk,keep,List.filter_cons]
  case branch =>
    split <;> simp_all [content_pair,compact_eq,EvmLang.High.brace,EvmLang.High.arm,
      apply_ite content,content_chunk,keep]
termination_by structural e

private theorem compactArgs_eq (path : Path) (i : Nat) (indent : String) (message : Bool)
    (xs : List Expr) :
    Aligned (compactArgs path i indent message xs) (EvmLang.High.printArgs path i indent message xs) := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    rw [compactArgs,EvmLang.High.printArgs]
    apply Aligned.cons
    · cases (if message && i == 2 then EvmLang.High.asciiPiece? (i::path) x else none) with
      | none => exact compact_eq ..
      | some => rfl
    · exact compactArgs_eq ..
termination_by structural xs
end

private theorem compactFunctions_eq (i : Nat) (fs : List Func) :
    content (compactFunctions i fs) = content (EvmLang.High.printFunctions i fs) := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih =>
    rw [compactFunctions,EvmLang.High.printFunctions]
    simp only [content_pair,EvmLang.High.brace,compact_eq,ih,localText,visible_eq]

/-- The optimized tape may have a different tree shape. Its ordered
    pieces agree once the two ignored marker constructors are removed. -/
private def compactTape (d : Document) :=
  assemble d (compactFunctions 1 d.functions) (compact [0] "" false d.body)

private theorem compactTape_eq (d : Document) : content (compactTape d) = content (tape d) := by
  have pair (a b : Tape) : content (EvmLang.High.Tape.pair a b) = content a ++ content b :=
    content_pair a b
  simp only [compactTape,tape,assemble,pair,compactFunctions_eq,compact_eq]

private theorem compactFold_eq (d : Document) (census : Array Inline.Info) (full : Bool) (s : State) :
    (pieces (compactTape d) []).foldl (emit census full) s =
      (pieces (tape d) []).foldl (emit census full) s := by
  rw [← fold_keep census full (pieces (compactTape d) []),← fold_keep census full (pieces (tape d) [])]
  exact congrArg (fun ps => List.foldl (emit census full) s ps) (compactTape_eq d)

/- Text extraction writes directly into both strings, avoiding
   allocations for every node of the print tape. Reuse the codec for special
   layouts, with its original path. In particular the binder census and
   the pending inline expression remain part of every intermediate state. -/
open private EvmLang.High.binary EvmLang.High.layout EvmLang.High.immediateExit
  from EvmLang.Codec

private structure Writer where
  census : Array Inline.Info
  full : Bool

private structure CallStyle where
  head : String
  sep : String
  close : Bool

@[inline] private def ordinary (op : String) : CallStyle := ⟨op ++ "(",", ",true⟩

private def style (name : String) (fields : List Field) (xs : List Expr) : CallStyle :=
  match fields,xs with
  | [],[_,_] =>
    if EvmLang.High.binary.contains name then ⟨"("," " ++ name ++ " ",true⟩ else ordinary name
  | [],[_] =>
    if name == "return" || name == "revert" then ⟨name ++ " ",", ",false⟩ else ordinary name
  | [],[] =>
    if name == "stop" || name == "invalid" then ⟨name,", ",false⟩ else ordinary name
  | _,_ => ordinary (name ++ EvmLang.High.layout fields)

namespace Writer
variable (w : Writer)

private def play (s : State) (t : Tape) : State := (pieces t []).foldl (emit w.census w.full) s

@[inline] private def put (s : State) (p : Piece) : State := emit w.census w.full s p
@[noinline] private def showText (s : State) (text : String) := w.put s (.visible text)

private theorem play_pair (s : State) (a b : Tape) :
    w.play s (a ++ b) = w.play (w.play s a) b := by
  change w.play s (EvmLang.High.Tape.pair a b) = _
  simp only [play,pieces,pieces_append a (pieces b []),List.foldl_append]

private theorem play_text (s : State) (t : String) :
    w.play s (EvmLang.High.visibleText t) = w.showText s t := rfl

private theorem play_one (s : State) (p : Piece) :
    w.play s (EvmLang.High.Tape.chunk [p]) = w.put s p := rfl

private theorem play_empty (s : State) : w.play s (EvmLang.High.Tape.chunk []) = s := rfl

private def special (s : State) (t : Tape) := descend w.census w.full t [] s
private theorem special_eq (s : State) (t : Tape) : w.special s t = w.play s t := by
  rw [special,descend_eq,resume]; rfl

private theorem separated (xs : List Tape) (sep a b : Tape) (s t : State)
    (eq : w.play s a = w.play t b) :
    w.play s (xs.foldl (fun acc item => acc ++ sep ++ item) a) =
      w.play t (xs.foldl (fun acc item => acc ++ sep ++ item) b) := by
  induction xs generalizing a b with
  | nil => exact eq
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [play_pair,play_pair,play_pair w t,play_pair w t,eq]

private theorem interleave (s : State) (sep : String) (x : Tape) (xs : List Tape) :
    w.play s (EvmLang.High.intercalate (visible sep) (x::xs)) =
      w.play (if xs.isEmpty then w.play s x else w.showText (w.play s x) sep)
        (EvmLang.High.intercalate (visible sep) xs) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [EvmLang.High.intercalate,EvmLang.High.intercalate,List.foldl_cons]
    apply separated
    rw [play_pair,play_pair]
    rfl

@[inline] private def closeCall (format : CallStyle) (s : State) :=
  if format.close then w.showText s ")" else s

private def readCall (s : State) (format : CallStyle) (ts : List Tape) :=
  w.closeCall format (w.play (w.showText s format.head)
    (EvmLang.High.intercalate (visible format.sep) ts))

private theorem application (s : State) (name : String) (ts : List Tape) :
    w.play s (EvmLang.High.application name ts) = w.readCall s (ordinary name) ts := by
  rw [EvmLang.High.application,play_pair,play_pair]
  rfl

private theorem primitive (s : State) (path : Path) (indent name : String)
    (fs : List Field) (xs : List Expr) (message : Bool) :
    w.play s (EvmLang.High.primitive name fs (compactArgs path 0 indent message xs)) =
      w.readCall s (style name fs xs) (compactArgs path 0 indent message xs) := by
  cases fs with
  | cons => exact application ..
  | nil =>
    rcases xs with _|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩
    · rw [compactArgs,EvmLang.High.primitive,style]
      split
      · rfl
      · exact application ..
    · rw [compactArgs,compactArgs,EvmLang.High.primitive,style]
      split
      · rw [play_pair]; rfl
      · exact application ..
    · rw [compactArgs,compactArgs,compactArgs,EvmLang.High.primitive,style]
      split
      · simp only [EvmLang.High.infixTape,play_pair,readCall,closeCall,ite_true,
          EvmLang.High.intercalate,List.foldl_cons,List.foldl_nil]; rfl
      · exact application ..
    · exact application ..

/-- Fixed charges dominate the separators in the formal projection.
    Copy the punctuation together with the common amounts. -/
@[inline] private def appendFee (s : String) : Fee → String
  | .fixed 3 => s ++ ", 3"
  | .fixed 2 => s ++ ", 2"
  | .fixed 1 => s ++ ", 1"
  | .fixed 8 => s ++ ", 8"
  | .fixed 10 => s ++ ", 10"
  | .fixed 5 => s ++ ", 5"
  | f => nextFee s f

private theorem appendFee_eq : appendFee = nextFee := by
  funext s f
  unfold appendFee
  split <;> first | rfl | (rw [nextFee,writeFee_eq,String.append_assoc]; rfl)

/-- Adjacent fixed charges are common. This combines only their printed
    separators. Every fee retains its own token and checkpoint. -/
private def writeTail (s : String) : List Fee → String
  | [] => s
  | .fixed 3::.fixed 3::.fixed 3::.fixed 3::fs => writeTail (s ++ ", 3, 3, 3, 3") fs
  | .fixed 3::.fixed 3::fs => writeTail (s ++ ", 3, 3") fs
  | f::fs => writeTail (appendFee s f) fs

private theorem writeTail_eq (s : String) (fs : List Fee) :
    writeTail s fs = fs.foldl nextFee s := by
  unfold writeTail
  split
  · rfl
  · rw [writeTail_eq]
    simp only [List.foldl_cons,nextFee,writeFee_eq,String.append_assoc]; rfl
  · rw [writeTail_eq]
    simp only [List.foldl_cons,nextFee,writeFee_eq,String.append_assoc]; rfl
  · rw [writeTail_eq,appendFee_eq,List.foldl_cons]
termination_by fs.length
decreasing_by all_goals simp_all <;> omega

private def bill (s : String) : List Fee → String
  | [] => s ++ "@gas() "
  | f::fs => writeTail (writeFee (s ++ "@gas(") f) fs ++ ") "

private theorem bill_eq (s : String) (fs : List Fee) : bill s fs = s ++ charge fs := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    rw [bill,writeTail_eq,nextFee_eq,charge_eq,EvmLang.High.chargeText]
    simp only [String.append_assoc]

@[inline] private def price (s : State) (fees : List Fee) :=
  {s with file := bill s.file fees,display := if w.full then "" else s.display}

private theorem price_eq (s : State) (fees : List Fee) :
    w.price s fees = w.put s (.hidden (charge fees)) := by
  simp [price,bill_eq,put,emit,add,Piece.text]

/-- Plain leaves emit no position markers on the text-only tape.
    Retain the complete path for every codec shorthand. -/
@[inline] private def child (path : Path) (i : Nat) : Expr → Path
  | .literal _ | .var _ | .buffer | .nextIter => []
  | _ => i::path

private theorem child_eq (path : Path) (i : Nat) (indent : String) (single : Bool)
    (e : Expr) (carried : Nat) :
    compact (child path i e) indent single e carried = compact (i::path) indent single e carried := by
  cases e <;> rfl

@[inline] private def openBlock (s : State) (indent : @& String) :=
  w.showText s ("{\n" ++ EvmLang.High.deeperIndent indent)

@[inline] private def closeBlock (s : State) (indent : @& String) :=
  w.showText s ("\n" ++ indent ++ "}")

mutual
private def expr (w : @& Writer) (s : State) (path : @& Path) (indent : @& String) (single : Bool) (e : @& Expr)
    (carried : Nat := 0) : State :=
  match e with
  | .literal v => w.showText s (literal v)
  | .var n => w.put s (.reference n)
  | .buffer => w.showText s "buffer"
  | .setBuffer value => w.expr (w.showText s "buffer = ") (child path 0 value) indent true value
  | .bind mutable ids value body =>
    let inside := if single then EvmLang.High.deeperIndent indent else indent
    let s := if single then w.openBlock s indent else s
    let step := if let some frame := EvmLang.High.frameTape? path e
      then w.special s frame
      else
        let s := w.put s (.binder ((if mutable then "mut " else "let ") ++ bindNames ids ++ " = "))
        let s := w.expr s (child path 0 value) inside true value
        w.expr (w.put s (.delimiter (";\n" ++ inside))) (child path 1 body) inside false body
    if single then w.closeBlock step indent else step
  | .assign n value => w.expr (w.showText s (localText n ++ " = ")) (child path 0 value) indent true value
  | .seq a b =>
    let inside := if single then EvmLang.High.deeperIndent indent else indent
    let s := if single then w.openBlock s indent else s
    let step :=
      if carried > 0 then w.expr (w.showText s "") (child path 1 b) inside false b (carried-1)
      else
        let rest := ";\n" ++ inside
        if let some (label,size) := EvmLang.High.transfer? a b then
          w.expr (w.showText (w.showText s label) rest) (child path 1 b) inside false b (size-1)
        else
          let s := w.expr s (child path 0 a) inside true a
          w.expr (w.showText s rest) (child path 1 b) inside false b
    if single then w.closeBlock step indent else step
  | .tuple xs =>
    if let some range := EvmLang.High.tupleRange? path xs then w.special s range
    else
      let label := if xs.length < 2 then "tuple(" else "("
      w.showText (w.args (w.showText s label) path 0 indent false ", " xs) ")"
  | .branch cond yes no =>
    let deeper := EvmLang.High.deeperIndent indent
    let condition := fun lead => w.showText (w.expr (w.showText s lead) (child path 0 cond) indent true cond) " "
    match yes,no with
    | .literal .unit,_ =>
      let s := condition "unless "
      if EvmLang.High.immediateExit no then
        w.showText (w.expr (w.showText s "{ ") (child path 2 no) deeper false no) " }"
      else w.closeBlock (w.expr (w.openBlock s indent) (child path 2 no) deeper false no) indent
    | _,.literal .unit =>
      let s := condition "if "
      if EvmLang.High.immediateExit yes then
        w.showText (w.expr (w.showText s "{ ") (child path 1 yes) deeper false yes) " }"
      else w.closeBlock (w.expr (w.openBlock s indent) (child path 1 yes) deeper false yes) indent
    | _,_ =>
      let s := w.openBlock (condition "if ") indent
      let s := w.showText (w.closeBlock (w.expr s (child path 1 yes) deeper false yes) indent) " else "
      if EvmLang.High.elseIf no then w.expr s (child path 2 no) indent true no
      else w.closeBlock (w.expr (w.openBlock s indent) (child path 2 no) deeper false no) indent
  | .andThen a b | .orElse a b =>
    let symbol := match e with | .andThen .. => " && " | _ => " || "
    let s := w.expr (w.showText s "(") (child path 0 a) indent true a
    w.showText (w.expr (w.showText s symbol) (child path 1 b) indent true b) ")"
  | .loop ks body =>
    let s := w.showText (w.put (w.showText s "loop") (EvmLang.High.resultType ks)) " "
    w.closeBlock (w.expr (w.openBlock s indent) (child path 0 body) (EvmLang.High.deeperIndent indent) false body) indent
  | .whileDo cond body =>
    let s := w.showText (w.expr (w.showText s "while ") (child path 0 cond) indent true cond) " "
    w.closeBlock (w.expr (w.openBlock s indent) (child path 1 body) (EvmLang.High.deeperIndent indent) false body) indent
  | .forIn i count body =>
    let s := w.showText (w.expr (w.showText s ("for " ++ localText i ++ " in 0..<")) (child path 0 count) indent true count) " "
    w.closeBlock (w.expr (w.openBlock s indent) (child path 1 body) (EvmLang.High.deeperIndent indent) false body) indent
  | .exitLoop value => w.expr (w.showText s "break ") (child path 0 value) indent true value
  | .nextIter => w.showText s "continue"
  | .builder n initial body =>
    let s := w.expr (w.showText s ("build_bytes " ++ localText n ++ " = ")) (child path 0 initial) indent true initial
    let s := w.openBlock (w.showText s " ") indent
    w.closeBlock (w.expr s (child path 1 body) (EvmLang.High.deeperIndent indent) false body) indent
  | .apply name fields xs =>
    let message := name == "abi.error_words_window" || name == "abi.error_copy_window"
    if let some t := EvmLang.High.cursor? path name fields xs then w.special s t
    else
      let f := style name fields xs
      w.closeCall f (w.args (w.showText s f.head) path 0 indent message f.sep xs)
  | .invoke n xs =>
    let s := w.showText s (EvmLang.High.funName n ++ "(")
    w.showText (w.args s path 0 indent false ", " xs) ")"
  | .meter fees body => w.expr (w.price s fees) (child path 0 body) indent true body
termination_by structural e

private def args (w : @& Writer) (s : State) (path : @& Path) (i : Nat) (indent : @& String) (message : Bool)
    (sep : @& String) (items : @& List Expr) : State :=
  match items with
  | [] => s
  | x::xs =>
    let quoted := if message && i == 2 then EvmLang.High.asciiPiece? (i::path) x else none
    let s := match quoted with
      | some t => w.special s t
      | none => w.expr s (child path i x) indent true x
    w.args (if xs.isEmpty then s else w.showText s sep) path (i+1) indent message sep xs
termination_by structural items
end

private def functions (w : @& Writer) (s : State) (index : Nat) (items : @& List Func) : State :=
  match items with
  | [] => s
  | f::fs =>
    let params := f.params.map fun (n, k) => localText n ++ ": " ++ EvmLang.High.kindName k
    let head := "fn " ++ EvmLang.High.funName f.name ++ "(" ++ String.intercalate ", " params ++ ")"
    let s := w.showText (w.put (w.showText s head) (EvmLang.High.resultType f.result)) " "
    let s := w.expr (w.openBlock s "") [index] "  " false f.body
    w.functions (w.showText (w.closeBlock s "") "\n\n") (index+1) fs

private theorem play_three (s : State) (x y z : Piece) :
    w.play s (EvmLang.High.Tape.chunk [x,y,z]) = w.put (w.put (w.put s x) y) z := rfl

private theorem play_if (s : State) (p : Prop) [Decidable p] (a b : Tape) :
    w.play s (if p then a else b) = if p then w.play s a else w.play s b := by
  split <;> rfl

mutual
private theorem expr_eq (s : State) (path : Path) (indent : String) (single : Bool)
    (e : Expr) (carried : Nat) :
    w.expr s path indent single e carried = w.play s (compact path indent single e carried) := by
  unfold expr compact
  cases e
  all_goals try simp only [openBlock,closeBlock,EvmLang.High.brace,EvmLang.High.infixTape,
    play_pair,play_one,play_three,visible_eq,play_text,price_eq,expr_eq,child_eq]
  all_goals try rfl
  case invoke =>
    rw [application,args_eq]
    rfl
  case tuple xs =>
    cases EvmLang.High.tupleRange? path xs with
    | some t => exact special_eq ..
    | none =>
      simp only [application,args_eq]
      split <;> rfl
  case apply name fields xs =>
    cases EvmLang.High.cursor? path name fields xs with
    | some t => exact special_eq ..
    | none =>
      simp only [primitive,args_eq]
      rfl
  case bind m ns x y =>
    cases single <;> cases EvmLang.High.frameTape? path (.bind m ns x y) <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,play_pair,play_one,special_eq,play_text]
  case seq a b =>
    cases single <;> simp only [Bool.false_eq_true,ite_false,ite_true,play_pair] <;> split
    all_goals try cases EvmLang.High.transfer? a b
    all_goals simp [play_pair,play_text]
  case branch =>
    split <;> simp_all [play_pair,EvmLang.High.brace,EvmLang.High.arm,
      play_if,play_text]
termination_by structural e

private theorem args_eq (s : State) (path : Path) (i : Nat) (indent : String) (message : Bool)
    (sep : String) (xs : List Expr) :
    w.args s path i indent message sep xs =
      w.play s (EvmLang.High.intercalate (visible sep) (compactArgs path i indent message xs)) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [args,compactArgs,interleave]
    have empty : (compactArgs path (i+1) indent message xs).isEmpty = xs.isEmpty := by
      cases xs <;> rfl
    rw [empty,args_eq]
    cases (if message && i == 2 then EvmLang.High.asciiPiece? (i::path) x else none) <;>
      simp only [special_eq,expr_eq,child_eq]
termination_by structural xs
end

private theorem functions_eq (s : State) (index : Nat) (fs : List Func) :
    w.functions s index fs = w.play s (compactFunctions index fs) := by
  induction fs generalizing index s with
  | nil => rfl
  | cons f fs ih =>
    rw [functions,compactFunctions,ih]
    simp only [play_pair,play_three,EvmLang.High.brace,visible_eq,play_text,expr_eq]
    rfl

end Writer

private def streaming (d : Document) (full : Bool) : State :=
  let w : Writer := ⟨LocalCensus.candidates d,full⟩
  let start := w.functions (w.put {} (.hidden (prologue d))) 1 d.functions
  let ready := if EvmLang.High.usesBuffer d.body || d.functions.any (fun f => EvmLang.High.usesBuffer f.body)
    then w.showText start "mut buffer = hex\"\";\n" else start
  w.expr ready [0] "" false d.body

private theorem streaming_eq (d : Document) (full : Bool) :
    streaming d full =
      (pieces (compactTape d) []).foldl (emit (LocalCensus.candidates d) full) {} := by
  let w : Writer := ⟨LocalCensus.candidates d,full⟩
  change _ = w.play {} (compactTape d)
  have pair (s : State) (a b : Tape) :
      w.play s (EvmLang.High.Tape.pair a b) = w.play (w.play s a) b := w.play_pair ..
  simp only [compactTape,assemble,pair,w.play_if,w.play_empty,w.play_text,w.play_one]
  unfold streaming
  rw [Writer.expr_eq,Writer.functions_eq]

private def direct (d : Document) (full : Bool) : String × String :=
  let s := streaming d full
  (s.file,if full then s.file else s.display)

@[csimp] theorem texts_eq : texts = direct := by
  funext d full
  rw [direct,streaming_eq,compactFold_eq]
  rfl

def projections (d : Document) := Coordinates.paired (plan d)

theorem projections_spec (d : Document) : projections d = d.projections := by
  rw [projections,plan_eq,Coordinates.paired_eq]
  rfl

private def spans (d : Document) : Located × Located :=
  Coordinates.paired (schedule d)

@[csimp] theorem projections_eq : projections = spans := by
  funext d
  rw [spans,schedule,visit_cons,visit]
  rfl

end Decompiler.High.Emission
