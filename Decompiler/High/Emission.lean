import EvmLang.Codec
import Decompiler.High.Coordinates
import Decompiler.High.LocalCensus

/-!
Reuse the fixed printer's expression and inline decisions. The local
traversal avoids measuring every concatenation and materializing a
second list just to concatenate its strings. All equalities refer to
the actual pinned projections, for arbitrary language documents.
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

private def tape (d : Document) :=
  let start := if EvmLang.High.usesBuffer d.body || d.functions.any (fun f => EvmLang.High.usesBuffer f.body)
    then EvmLang.High.visibleText "mut buffer = hex\"\";\n" else EvmLang.High.Tape.chunk []
  EvmLang.High.Tape.pair (EvmLang.High.Tape.pair
    (EvmLang.High.Tape.pair (EvmLang.High.Tape.chunk [.hidden (prologue d)])
      (EvmLang.High.printFunctions 1 d.functions)) start)
    (EvmLang.High.printExpr [0] "" false d.body)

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

@[inline] private def emit (census : Array Inline.Info) (full : Bool) (s : State) (item : Piece) : State :=
  match item with
  | .skipBinders n => {s with index := s.index+n}
  | .binder original => Id.run do
    let info := census[s.index]?.getD default
    let next := {s with index := s.index+1}
    if let some n := info.name then
      if info.count == 1 && s.capture.isNone && s.pending.all (fun e =>
          e.name != n && e.text.utf8ByteSize ≤ 52 && e.depth < 4) then
        return add full {next with capture := some ⟨n,"",1⟩} ("@inline " ++ EvmLang.High.localName n ++ " = ") ""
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
    let name := EvmLang.High.localName n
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
        cases full <;> simp_all [emit,view,add,output_cons,Piece.text,summarize,Id.run,pure] <;> rfl
  case reference n =>
    cases p with
    | none =>
      cases c <;> exact ⟨_,rfl,by cases full <;>
        simp [emit,view,add,output_cons,Piece.text,summarize]⟩
    | some expr =>
      cases c <;> cases same : (binder expr == n) <;>
        simp only [advance, Option.filter, same, Bool.false_eq_true, ite_false, ite_true, pure,
          Option.isSome_some, Option.isSome_none, Option.map_some, Option.map_none,
          Option.getD_some, Option.getD_none]
      all_goals
        refine ⟨_,rfl,?_⟩
        cases full <;> simp [emit,view,add,output_cons,Piece.text,summarize,Option.filter,same,positions,captureExpr]

private theorem loop_eq (census : Array Inline.Info) (full : Bool) (ps : List Piece) (s : InlineCursor) :
    view full ((forIn (m := Id) ps s (advance census)).run) =
      ps.foldl (emit census full) (view full s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨t,ok,same⟩ := step_eq census full s p
    rw [List.forIn_cons,List.foldl_cons,ok,← same]
    exact ih t

/-- Consume the printer's tree directly, visiting left pieces first.
    Tail calls keep the evaluation stack bounded even on long programs. -/
private def traverse (census : Array Inline.Info) (full : Bool) :
    List EvmLang.High.Tape → State → State
  | [], s => s
  | EvmLang.High.Tape.chunk items::rest, s =>
    traverse census full rest (items.foldl (emit census full) s)
  | EvmLang.High.Tape.pair a b::rest, s => traverse census full (a::b::rest) s
termination_by stack _ => weight stack
decreasing_by all_goals simp only [weight,EvmLang.High.Tape.weight] <;> omega

private theorem traverse_cons (census : Array Inline.Info) (full : Bool) (t : EvmLang.High.Tape)
    (rest : List EvmLang.High.Tape) (s : State) :
    traverse census full (t::rest) s =
      traverse census full rest ((pieces t []).foldl (emit census full) s) := by
  induction t generalizing rest s with
  | chunk items => rw [traverse,pieces,List.append_nil]
  | pair a b ih jh => rw [traverse,ih,jh,pieces,pieces_append a (pieces b []),List.foldl_append]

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

private def direct (d : Document) (full : Bool) : String × String :=
  let s := traverse (LocalCensus.candidates d) full [tape d] {}
  (s.file,if full then s.file else s.display)

@[csimp] theorem texts_eq : texts = direct := by
  funext d full
  rw [direct,traverse_cons,traverse]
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
