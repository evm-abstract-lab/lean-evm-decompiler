import Lean.Data.Json

/-!
Small records with the same fields are built once per instruction,
occurrence or origin. Construct their final tree directly. All keys
and subtree sizes are fixed by a definitional equality with the usual
`Json.mkObj` for arbitrary field values.
-/
namespace Decompiler.High.Records
open Lean


def checkpoint (pc width code gas : Json) : Json :=
  Json.mkObj [
    ("pc",pc), ("width",width), ("opcode",code),
    ("gas",gas)]

private def checkpointTree (pc width code gas : Json) : Json :=
  .obj ⟨⟨(.inner 4 "pc" pc
          (.inner 2 "opcode" code (.inner 1 "gas" gas .leaf .leaf) .leaf)
          (.inner 1 "width" width .leaf .leaf))⟩⟩

@[csimp] theorem checkpoint_eq : checkpoint = checkpointTree := by
  funext pc width code gas
  rfl

def origin (hirIndex pc first past kind : Json) : Json :=
  Json.mkObj [
    ("hirIndex",hirIndex), ("pc",pc), ("start",first),
    ("end",past), ("kind",kind)]

private def originTree (hirIndex pc first past kind : Json) : Json :=
  .obj ⟨⟨(.inner 5 "pc" pc
          (.inner 3 "hirIndex" hirIndex
            (.inner 1 "end" past .leaf .leaf)
            (.inner 1 "kind" kind .leaf .leaf))
          (.inner 1 "start" first .leaf .leaf))⟩⟩

@[csimp] theorem origin_eq : origin = originTree := by
  funext hirIndex pc first past kind
  rfl

def site (id step role precision first past readingFirst readingPast origins : Json) : Json :=
  Json.mkObj [
    ("id",id), ("step",step), ("role",role),
    ("precision",precision), ("start",first), ("end",past),
    ("readingStart",readingFirst), ("readingEnd",readingPast), ("origins",origins)]

private def siteTree (id step role precision first past readingFirst readingPast origins : Json) : Json :=
  .obj ⟨⟨(.inner 9 "role" role
          (.inner 6 "precision" precision
            (.inner 3 "id" id
              (.inner 1 "end" past .leaf .leaf)
              (.inner 1 "origins" origins .leaf .leaf))
            (.inner 2 "readingEnd" readingPast
              .leaf
              (.inner 1 "readingStart" readingFirst .leaf .leaf)))
          (.inner 2 "step" step (.inner 1 "start" first .leaf .leaf) .leaf))⟩⟩

@[csimp] theorem site_eq : site = siteTree := by
  funext id step role precision first past readingFirst readingPast origins
  rfl

def opcode (pc past name bytes immediate : Json) : Json :=
  Json.mkObj [
    ("pc",pc), ("end",past), ("name",name),
    ("bytes",bytes), ("immediate",immediate)]

private def opcodeTree (pc past name bytes immediate : Json) : Json :=
  .obj ⟨⟨(.inner 5 "name" name
          (.inner 3 "end" past
            (.inner 1 "bytes" bytes .leaf .leaf)
            (.inner 1 "immediate" immediate .leaf .leaf))
          (.inner 1 "pc" pc .leaf .leaf))⟩⟩

@[csimp] theorem opcode_eq : opcode = opcodeTree := by
  funext pc past name bytes immediate
  rfl

def item (pc value : Json) : Json :=
  Json.mkObj [
    ("pc",pc), ("value",value)]

private def itemTree (pc value : Json) : Json :=
  .obj ⟨⟨(.inner 2 "pc" pc .leaf (.inner 1 "value" value .leaf .leaf))⟩⟩

@[csimp] theorem item_eq : item = itemTree := by
  funext pc value
  rfl

def position (first past readingFirst readingPast : Json) : Json :=
  Json.mkObj [
    ("start",first), ("end",past), ("readingStart",readingFirst),
    ("readingEnd",readingPast)]

private def positionTree (first past readingFirst readingPast : Json) : Json :=
  .obj ⟨⟨(.inner 4 "readingStart" readingFirst
          (.inner 2 "end" past .leaf (.inner 1 "readingEnd" readingPast .leaf .leaf))
          (.inner 1 "start" first .leaf .leaf))⟩⟩

@[csimp] theorem position_eq : position = positionTree := by
  funext first past readingFirst readingPast
  rfl

def instruction (action baseGas required produced span : Json) : Json :=
  Json.mkObj [
    ("action",action), ("baseGas",baseGas), ("required",required),
    ("produced",produced), ("span",span)]

private def instructionTree (action baseGas required produced span : Json) : Json :=
  .obj ⟨⟨(.inner 5 "baseGas" baseGas
          (.inner 1 "action" action .leaf .leaf)
          (.inner 3 "required" required
            (.inner 1 "produced" produced .leaf .leaf)
            (.inner 1 "span" span .leaf .leaf)))⟩⟩

@[csimp] theorem instruction_eq : instruction = instructionTree := by
  funext action baseGas required produced span
  rfl

end Decompiler.High.Records
