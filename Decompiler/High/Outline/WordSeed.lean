import Decompiler.High.Outline.WordEntry

namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

private def keepArg (e : Expr) (slot : Nat) (rest : List (Nat × Nat)) :=
  match e with
  | .var n => (n,slot)::rest
  | _ => rest

/-- The loop results shadow the caller's locals. Only a bare variable
    names the value held in its parameter slot. The image is the one
    returned by the loop, even when the initial image differs. -/
def seedNames (j : Nat) (args : List Expr) : Names :=
  let inputs := match args with
    | [a,b,c] => keepArg a 1 (keepArg b 2 (keepArg c 3 []))
    | _ => []
  ⟨(j,12)::(j+1,13)::(j+2,14)::inputs,15,16,true⟩

private theorem readCons {im x args v vs} (read : readTerms im x args = some (v::vs)) :
    ∃ e es, args = e::es ∧ readTerm im x e = some v ∧ readTerms im x es = some vs := by
  cases args with
  | nil => simp [readTerms] at read
  | cons e es =>
    simp only [readTerms,bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,first,_,rest,same⟩ := read
    cases same
    exact ⟨e,es,rfl,first,rest⟩

private theorem kept {im x e v slot rest n k} (read : readTerm im x e = some v)
    (hit : (keepArg e slot rest).lookup n = some k) :
    (k = slot ∧ x.lookup n = some v) ∨ rest.lookup n = some k := by
  unfold keepArg at hit
  split at hit
  · rw [List.lookup] at hit
    split at hit
    · rename_i eq
      rw [beq_iff_eq.mp eq]
      exact .inl ⟨(Option.some.inj hit).symm,read⟩
    · exact .inr hit
  · exact .inr hit

theorem seedMatch {im : Option Scalar} {x : Locals} {args : List Expr} {input : Words}
    (j : Nat) (w : Words) (m initial : ByteArray)
    (read : readTerms im x args = some input.values) :
    Matches (seedNames j args) (w.locals j x)
      (w.locals 12 ((15,contents m)::params input initial)) m := by
  refine ⟨fun _ => rfl,fun _ => by simp [seedNames],?_⟩
  intro n k hit
  simp only [seedNames,Words.locals,List.lookup] at hit ⊢
  split at hit
  · cases hit
    exact ⟨by decide,w.src,rfl,rfl⟩
  split at hit
  · cases hit
    exact ⟨by decide,w.dst,rfl,rfl⟩
  split at hit
  · cases hit
    exact ⟨by decide,w.size,rfl,rfl⟩
  obtain ⟨a,as,rfl,ha,more⟩ := readCons read
  obtain ⟨b,bs,rfl,hb,more⟩ := readCons more
  obtain ⟨c,cs,rfl,hc,more⟩ := readCons more
  cases cs with
  | cons => simp [readTerms,bind,Option.bind_eq_some_iff] at more
  | nil =>
    rcases kept ha hit with ⟨rfl,found⟩ | hit
    · exact ⟨by decide,_,found,rfl⟩
    rcases kept hb hit with ⟨rfl,found⟩ | hit
    · exact ⟨by decide,_,found,rfl⟩
    rcases kept hc hit with ⟨rfl,found⟩ | hit
    · exact ⟨by decide,_,found,rfl⟩
    contradiction

end Decompiler.High.Outline.WordLoop
