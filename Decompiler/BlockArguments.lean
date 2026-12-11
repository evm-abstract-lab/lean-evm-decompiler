import Decompiler.SSA
import Decompiler.Reading.CopyText
import Std.Data.HashMap
import Std.Data.HashSet

namespace Decompiler.BlockArguments

/-- Dynamic binding points. An entry argument is sampled each time its source
    block is entered. An instruction argument is sampled before that opcode. -/
inductive Point where
  | block (pc : Nat)
  | instruction (pc : Nat)
  deriving DecidableEq, Hashable, Inhabited, Repr

structure Parameter where
  point : Point
  slot : Nat
  deriving DecidableEq, Hashable, Inhabited, Repr

/-- A sparse SSA signature projects actual incoming operands simultaneously.
    A missing operand remains missing, so a binding cannot cure underflow. -/
def bind {α : Type} (params : List Parameter) (at_ : Point) (operands : List α) :
    List (Parameter × Option α) :=
  (params.filter (·.point == at_)).map fun p => (p,operands[p.slot]?)

theorem bind_exact {α : Type} (actual : List α) {p : Parameter} {ps : List Parameter} (used : p ∈ ps) :
    (bind ps p.point actual).lookup p = some actual[p.slot]? := by
  induction ps with
  | nil => simp at used
  | cons q qs ih =>
    by_cases same : p = q
    · subst q; simp [bind]
    · have tail := ih (List.mem_cons.mp used |>.resolve_left same)
      by_cases point : q.point = p.point <;> simp_all [bind,List.lookup,beq_eq_false_iff_ne.mpr same]

-- Only the typed formatters emit these delimiters. Source byte strings are
-- encoded as hex or printable ASCII comments. Never reinterpret user text
-- resembling an identifier, an instruction mnemonic or a legacy stack slot.
private def openMark := String.singleton (Char.ofNat 30)
private def closeMark := String.singleton (Char.ofNat 31)

def Parameter.mark (p : Parameter) : String :=
  let site := match p.point with | .block pc => "b" ++ toString pc | .instruction pc => "i" ++ toString pc
  openMark ++ site ++ "." ++ toString p.slot ++ closeMark

private def parse (code : String) : Option Parameter := do
  let [site,depth] := code.splitOn "." | none
  let pc ← (site.drop 1).toString.toNat?
  let slot ← depth.toNat?
  if site.startsWith "b" then return ⟨.block pc,slot⟩
  if site.startsWith "i" then return ⟨.instruction pc,slot⟩
  none

inductive Fragment where
  | text (value : String)
  | argument (param : Parameter)
  /-- A failed copy certificate requests the existing physical-source fallback.
      It is not rendered as a successful, partially cleaned document. -/
  | copyFailure
  deriving Inhabited

def fragments (text : String) : Array Fragment := Id.run do
  let some text := Reading.CopyText.clean? text | return #[.copyFailure]
  let first::rest := text.splitOn openMark | return #[]
  let mut out := #[Fragment.text first]
  for part in rest do
    let head := part.toSlice.takeWhile (fun c => c != Char.ofNat 31)
    let tail := part.toSlice.drop head.toString.length
    if tail.startsWith closeMark then
      if let some param := parse head.toString then
        out := (out.push (.argument param)).push (.text (tail.drop 1).toString)
        continue
    out := out.push (.text (openMark ++ part))
  return out

def copyFailed (doc : Array Fragment) : Bool :=
  doc.any fun | .copyFailure => true | _ => false

def parameters (doc : Array Fragment) : Std.HashSet Parameter :=
  doc.foldl (fun s f => match f with | .argument p => s.insert p | _ => s) {}

def signature (args : List (Nat × String)) : String := Id.run do
  let mut columns := #[]
  let mut next := 0
  for (slot,name) in args do
    if next < slot then
      if next+1 == slot then columns := columns.push "_"
      else columns := columns.push s!"skip({slot-next})"
    columns := columns.push name
    next := slot+1
  return "(" ++ String.intercalate ", " columns.toList ++ ")"

/-- Assign a single name to each source formal, then emit its declaration.
    Declarations are bound on source visits, irrespective of textual order. -/
def finish (doc : Array Fragment) : String := Id.run do
  let mut names : Std.HashMap Parameter String := {}
  let mut groups : Std.HashMap Point (List (Nat × String)) := {}
  let mut out := ""
  for frag in doc do
    match frag with
    | .text value => out := out ++ value
    | .copyFailure => pure ()
    | .argument p =>
      if let some name := names[p]? then out := out ++ name
      else
        let stem := match p.point with | .block _ => "arg" | .instruction _ => "operand"
        let name := stem ++ toString (names.size+1)
        names := names.insert p name
        groups := groups.insert p.point ((p.slot,name)::groups.getD p.point [])
        out := out ++ name
  if groups.isEmpty then return out
  let key := fun p => match p with | Point.block pc => 2*pc | .instruction pc => 2*pc+1
  let decls := (groups.toList.mergeSort (fun a b => key a.1 ≤ key b.1)).map fun (point,args) =>
    let site := match point with | .block pc => s!"block @{pc}" | .instruction pc => s!"instruction @{pc}"
    "    " ++ site ++ signature (args.mergeSort (fun a b => a.1 ≤ b.1))
  return out ++ "\n\nsource parameters {\n" ++ String.intercalate "\n" decls ++ "\n}"

end Decompiler.BlockArguments
