import Batteries.Tactic.OpenPrivate
import EvmSemantics.Data.Hex

namespace Decompiler.High.RuntimeInput
open EvmSemantics

private def cliDigits (text : String) : String :=
  let trimmed := text.trimAscii.toString
  if trimmed.startsWith "0x" || trimmed.startsWith "0X" then
    (trimmed.drop 2).toString else trimmed

private def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- CLI grammar and diagnostic order. Only leading and trailing ASCII
    whitespace is removed before recognizing a prefix. Internal whitespace
    is removed afterward, never turning "0 x" into a prefix. -/
def reference (text : String) : Except String ByteArray := do
  let digits := (cliDigits text).toList.filter (!·.isWhitespace)
  unless digits.all isHexDigit do throw "expected hexadecimal bytecode"
  unless digits.length % 2 == 0 do throw "hex bytecode must contain complete bytes"
  return Hex.hexToBytes (String.ofList digits)

private def checked (text clean : String) : Except String ByteArray := do
  if clean.all isHexDigit then
    unless clean.length % 2 == 0 do throw "hex bytecode must contain complete bytes"
    return Hex.hexToBytes clean
  else reference text

/-- Most inputs have no embedded whitespace. Keep this inexpensive
    validation path for the odd-length diagnostic as well. -/
def parse (text : String) : Except String ByteArray := checked text (cliDigits text)

private theorem digit_not_space (c : Char) (ok : isHexDigit c = true) :
    (!c.isWhitespace) = true := by
  simp [Char.isWhitespace]
  repeat' first | constructor | (intro eq; subst c; revert ok; decide)

/-- Includes mixed case, either prefix, incomplete pairs, arbitrary
    whitespace and invalid characters, with the original error messages. -/
theorem parse_eq (text : String) : parse text = reference text := by
  unfold parse checked
  split
  · rename_i good
    rw [String.all_bool_eq] at good
    have exactDigits : (cliDigits text).toList.filter (!·.isWhitespace) = (cliDigits text).toList :=
      List.filter_eq_self.mpr (fun c h => digit_not_space c (List.all_eq_true.mp good c h))
    simp [reference,exactDigits,good,String.length_toList]
  · rfl

/- The EVM helper decodes a list in a while loop. Its unrolling law
   requires a fixed point, supplied here by structural list recursion. -/
open private repeatM_eq from Init.While

private abbrev Cursor := ByteArray × List Char

@[inline] private def appendPair (out : ByteArray) (hi lo : Char) :=
  out.push (UInt8.ofNat (Hex.hexVal hi * 16 + Hex.hexVal lo))

private def step : Cursor → Id (Cursor ⊕ Cursor)
  | (out,[]) => Sum.inr (out,[])
  | (out,[_]) => Sum.inl (out,[])
  | (out,hi::lo::tl) => Sum.inl (appendPair out hi lo,tl)

private def pairs (out : ByteArray) : List Char → ByteArray
  | hi::lo::tl => pairs (appendPair out hi lo) tl
  | _ => out

private theorem decode_pairs (cs : List Char) (out : ByteArray) :
    repeatM step (out,cs) = (pairs out cs,[]) := by
  have fixed : ∃ g, repeatM.body step g = g := by
    refine ⟨fun q => (pairs q.1 q.2,[]),?_⟩
    funext q
    rcases q with ⟨out,_|⟨hi,_|⟨lo,tl⟩⟩⟩ <;> rfl
  rw [repeatM_eq _ fixed]
  match cs with
  | [] => rfl
  | [_] => exact decode_pairs [] out
  | hi::lo::tl => exact decode_pairs tl (appendPair out hi lo)
termination_by cs.length
decreasing_by all_goals simp <;> omega

private theorem strip_eq (s : String) (ok : s.toList.all isHexDigit = true) :
    Hex.strip0x s = s := by
  rw [Hex.strip0x]
  split
  · rename_i h
    rcases h with h|h <;> obtain ⟨tail,eq⟩ := String.startsWith_string_iff.mp h
    · rw [← eq,show "0x".toList = ['0','x'] from rfl] at ok
      contradiction
    · rw [← eq,show "0X".toList = ['0','X'] from rfl] at ok
      contradiction
  · rfl

private theorem pairs_eq (s : String) (ok : s.toList.all isHexDigit = true)
    (even : s.toList.length % 2 = 0) :
    Hex.hexToBytes s = pairs .empty s.toList := by
  rw [Hex.hexToBytes,strip_eq s ok]
  simp only [even,show (0 == 1) = false from rfl,Bool.false_eq_true,ite_false]
  change (repeatM (m := Id) (α := Cursor) (β := Cursor) _ (.empty,s.toList)).1 = _
  have step_eq (f : Cursor → Id (Cursor ⊕ Cursor)) (h : f = step) :
      (repeatM f (.empty,s.toList)).1 = pairs .empty s.toList := by rw [h,decode_pairs]
  apply step_eq
  funext q
  rcases q with ⟨out,_|⟨hi,_|⟨lo,tl⟩⟩⟩ <;> rfl

/-- Read two hexadecimal characters at a time and write the byte
    immediately. Fall back to the reference grammar on any mismatch. -/
private def decode (s : String) (p : s.Pos) (out : ByteArray) : Option ByteArray :=
  if h : p = s.endPos then some out else
  let q := p.next h
  if h' : q = s.endPos then none else
  let hi := p.get h
  let lo := q.get h'
  if isHexDigit hi && isHexDigit lo then decode s (q.next h') (appendPair out hi lo)
  else none
termination_by p

private theorem decoded (s : String) (p : s.Pos) (out bytes : ByteArray)
    (ok : decode s p out = some bytes) :
    let cs := (s.sliceFrom p).copy.toList
    cs.all isHexDigit = true ∧ cs.length % 2 = 0 ∧ pairs out cs = bytes := by
  rw [decode] at ok
  dsimp only at ok
  split at ok
  · subst p
    simpa [pairs] using ok
  · rename_i h
    split at ok
    · contradiction
    · rename_i h'
      split at ok
      · rename_i good
        have ih := decoded s ((p.next h).next h') _ _ ok
        rw [(p.splits_next_right h).copy_sliceFrom_eq,((p.next h).splits_next_right h').copy_sliceFrom_eq]
        simp only [String.toList_append,String.toList_singleton,List.singleton_append,
          List.all_cons,List.length_cons,pairs]
        rw [Bool.and_eq_true] at good
        exact ⟨by simp only [good.1,good.2,ih.1,Bool.and_true], by
          have hlen := ih.2.1
          omega, ih.2.2⟩
      · contradiction
termination_by p

private def direct (text : String) : Except String ByteArray :=
  let s := cliDigits text
  if s.length % 2 == 0 then
    match decode s s.startPos (.emptyWithCapacity (s.utf8ByteSize / 2)) with
    | some bytes => .ok bytes
    | none => reference text
  else checked text s

@[csimp] private theorem parse_direct : parse = direct := by
  funext text
  simp only [direct]
  split
  · split
    · rename_i bytes ok
      have h := decoded _ _ _ bytes ok
      simp only [String.sliceFrom_startPos,String.copy_toSlice] at h
      obtain ⟨valid,even,eq⟩ := h
      rw [parse,checked]
      rw [String.all_bool_eq,ite_eq_left valid,pairs_eq _ valid even,← String.length_toList,even]
      exact congrArg Except.ok eq
    · exact parse_eq text
  · rfl

end Decompiler.High.RuntimeInput
