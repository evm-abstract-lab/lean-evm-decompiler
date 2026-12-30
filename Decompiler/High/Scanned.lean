import Decompiler.High.Decoded
import Decompiler.High.Emission

/-!
Read the checked language directly from a string. The decoder in the
pinned codec first allocates a list of every character. Here we fuse
that list with its consumer. The proofs compare arbitrary input strings,
including malformed ones and quoted strings containing punctuation.
Compiled checks also specialize the pinned expression parser and compare
the entire parsed document with borrowed tree and list traversals.
-/
namespace Decompiler.High.Scanned
open EvmLang.High
open private EvmLang.High.decode EvmLang.High.tokenize EvmLang.High.maxDocumentBytes
  EvmLang.High.maxTokens EvmLang.High.maxNesting EvmLang.High.readHex
  EvmLang.High.declarations EvmLang.High.expression from EvmLang.Codec
open private EvmLang.hexHi EvmLang.hexLo from EvmLang.Hex

private abbrev Cursor := List String × String × Bool

/-- The body of the fixed codec's loop. The equality below checks
    this transcription by definitional equality. -/
private def advance (ch : Char) (q : Cursor) : Id (ForInStep Cursor) := do
  let mut pieces := q.1
  let mut current := q.2.1
  let mut quoted := q.2.2
  if quoted then
    current := current.push ch
    if ch == '"' then quoted := false
  else if ch == '"' && current == "ascii" then
    current := current.push ch
    quoted := true
  else if ch.isWhitespace || "(){},;<>:".toList.contains ch then
    unless current.isEmpty do
      pieces := current :: pieces
      current := ""
    unless ch.isWhitespace do pieces := String.singleton ch :: pieces
  else current := current.push ch
  return .yield (pieces,current,quoted)

private def finish (q : Cursor) :=
  if q.2.1.isEmpty then q.1.reverse else (q.2.1::q.1).reverse

private theorem peel (s : String) :
    EvmLang.High.tokenize s = finish ((forIn (m := Id) s.toList ([],"",false) advance).run) := rfl

@[inline] private def punctuation (c : Char) : Bool :=
  c == '(' || c == ')' || c == '{' || c == '}' || c == ',' || c == ';' ||
  c == '<' || c == '>' || c == ':'

private theorem punctuation_eq (c : Char) :
    punctuation c = "(){},;<>:".toList.contains c := by
  change punctuation c = ['(',')','{','}',',',';','<','>',':'].contains c
  apply Bool.eq_iff_iff.mpr
  simp [punctuation,or_assoc]

/-- Retain the shared literal for a punctuation token. -/
@[inline] private def mark (c : Char) : String :=
  match c with
  | '(' => "(" | ')' => ")" | '{' => "{" | '}' => "}"
  | ',' => "," | ';' => ";" | '<' => "<" | '>' => ">" | ':' => ":"
  | c => String.singleton c

private theorem mark_eq (c : Char) : mark c = String.singleton c := by
  unfold mark; split <;> rfl

@[inline] private def step (q : Cursor) (c : Char) : Cursor :=
  let (pieces,current,quoted) := q
  if quoted then (pieces,current.push c,if c == '"' then false else true)
  else if c == '"' && current == "ascii" then (pieces,current.push c,true)
  else if c.isWhitespace || punctuation c then
    let pieces := if current.isEmpty then pieces else current::pieces
    (if c.isWhitespace then pieces else mark c::pieces,"",false)
  else (pieces,current.push c,false)

private theorem step_eq (q : Cursor) (c : Char) :
    advance c q = .yield (step q c) := by
  rcases q with ⟨xs,s,b⟩
  simp only [advance,step,punctuation_eq,mark_eq,pure]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals repeat' first | rfl | (split <;> try rfl)
  all_goals simp_all

private theorem tokens_list (cs : List Char) (q : Cursor) :
    (forIn (m := Id) cs q advance).run = cs.foldl step q := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [List.forIn_cons]
    simp only [step_eq]
    exact ih _

def tokenize (s : String) : List String := finish (s.toList.foldl step ([],"",false))

theorem tokenize_eq (s : String) : tokenize s = EvmLang.High.tokenize s := by
  rw [peel,tokens_list,tokenize]

private theorem extract_next {s : String} {first pos : s.Pos} (le : first ≤ pos)
    (h : pos ≠ s.endPos) :
    String.extract first (pos.next h) = (String.extract first pos).push (pos.get h) := by
  apply String.toByteArray_inj.mp
  rw [String.toByteArray_extract,String.toByteArray_push,String.toByteArray_extract,
    pos.utf8Encode_get_eq_extract h,String.Pos.offset_next,String.Pos.Raw.byteIdx_add_char]
  exact ByteArray.extract_eq_extract_append_extract _ le (Nat.le_add_right ..)

private theorem extract_self {s : String} (pos : s.Pos) : String.extract pos pos = "" := by
  rw [String.extract_eq_copy_slice pos pos (String.Pos.le_refl _),String.copy_slice_self]

private theorem extract_isEmpty {s : String} {first pos : s.Pos} (le : first ≤ pos) :
    (String.extract first pos).isEmpty = true ↔ first = pos := by
  rw [String.extract_eq_copy_slice first pos le,String.Slice.isEmpty_copy,String.isEmpty_slice]

private theorem ascii_eq {s : String} {first pos : s.Pos} (le : first ≤ pos) :
    (s.slice first pos le == "ascii".toSlice) = (String.extract first pos == "ascii") := by
  apply Bool.eq_iff_iff.mpr
  simp [String.Slice.beq_eq_decide,String.extract_eq_copy_slice first pos le]

/-- A single digit or operator is common enough to share its spelling.
    Check the actual character boundary before replacing an extraction,
    including when the document contains multibyte characters. -/
@[inline] private def tiny (c : Char) : String :=
  match c with
  | '0' => "0" | '1' => "1" | '2' => "2" | '3' => "3" | '4' => "4"
  | '5' => "5" | '6' => "6" | '7' => "7" | '8' => "8" | '9' => "9"
  | '=' => "=" | '+' => "+" | '-' => "-" | '*' => "*" | '&' => "&"
  | c => String.singleton c

private theorem tiny_eq (c : Char) : tiny c = String.singleton c := by
  unfold tiny; split <;> rfl

@[inline] private def word {s : String} (first pos : s.Pos) : String :=
  if h : first = s.endPos then String.extract first pos
  else if first.next h = pos then tiny (first.get h) else String.extract first pos

private theorem word_eq {s : String} (first pos : s.Pos) : word first pos = String.extract first pos := by
  unfold word
  split
  · rfl
  split
  · rename_i h eq
    subst pos
    rw [tiny_eq,extract_next (String.Pos.le_refl first) h,extract_self]
    rfl
  · rfl

@[inline] private def flush {s : String} (first pos : s.Pos) (done : List String) : List String :=
  if first = pos then done else word first pos :: done

/-- Keep an unfinished token as a range of the input. Only copy its bytes
    when it ends. Slice equality checks the five-byte prefix at quotes
    without copying long or malformed tokens containing repeated quotes. -/
private def consume (s : @& String) (pos first : s.Pos) (le : first ≤ pos)
    (done : List String) (quoted : Bool) : List String :=
  if h : pos = s.endPos then flush first pos done
  else
    let c := pos.get h
    let next := pos.next h
    have keep := String.Pos.le_trans le (String.Pos.le_next (h := h))
    if quoted then consume s next first keep done (if c == '"' then false else true)
    else if c == '"' && (s.slice first pos le == "ascii".toSlice) then
      consume s next first keep done true
    else if c.isWhitespace || punctuation c then
      let done := flush first pos done
      consume s next next (String.Pos.le_refl _) (if c.isWhitespace then done else mark c::done) false
    else consume s next first keep done false
termination_by pos

private theorem consume_eq (s : String) (pos first : s.Pos) (le : first ≤ pos)
    (done : List String) (quoted : Bool) :
    (consume s pos first le done quoted).reverse =
      finish ((s.sliceFrom pos).copy.toList.foldl step (done,String.extract first pos,quoted)) := by
  rw [consume]
  split
  · subst pos
    simp
    simp only [finish,flush,word_eq,extract_isEmpty le]
    split <;> rfl
  · rename_i h
    rw [(pos.splits_next_right h).copy_sliceFrom_eq,String.toList_append,
      String.toList_singleton,List.singleton_append,List.foldl_cons]
    simp only [step,flush,word_eq,ascii_eq le,extract_isEmpty le,← extract_next le h]
    split
    · exact consume_eq s (pos.next h) _ _ _ _
    · split
      · exact consume_eq s (pos.next h) _ _ _ _
      · split
        · simpa only [extract_self] using consume_eq s (pos.next h) (pos.next h)
            (String.Pos.le_refl _) _ false
        · exact consume_eq s (pos.next h) _ _ _ _
termination_by pos

/-- Count the complete token list while restoring its original order. -/
private def restore : List String → List String → Nat → List String × Nat
  | [],ys,n => (ys,n)
  | x::xs,ys,n => restore xs (x::ys) (n+1)

private theorem restore_eq (xs ys : List String) (n : Nat) :
    restore xs ys n = (xs.reverse ++ ys,n+xs.length) := by
  induction xs generalizing ys n with
  | nil => rfl
  | cons x xs ih =>
    simp only [restore,ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show n + 1 + xs.length = n + (xs.length+1) by omega]

@[inline] private def scan (s : String) : List String × Nat :=
  restore (consume s s.startPos s.startPos (String.Pos.le_refl _) [] false) [] 0

def stream (s : String) : List String := (scan s).1

/-- Keep structural list recursion for reduction of concrete files in
    the kernel. The compiled traversal can consume the string directly.
    This compiler simplification is an equality on the entire function. -/
@[csimp] theorem tokenize_eq_stream : tokenize = stream := by
  funext s
  simp [stream,scan,restore_eq,consume_eq,extract_self,tokenize]

private def counted (s : String) : List String × Nat :=
  let tokens := tokenize s
  (tokens,tokens.length)

@[csimp] private theorem counted_eq : counted = scan := by
  funext s
  simp [counted,tokenize_eq_stream,stream,scan,restore_eq]

/-- Compare the literal body in place, consuming exactly two digits per
    byte. The expected spelling is only materialized in the proof. -/
private def matchesCode (s : String.Slice) (pos : s.Pos) : EvmLang.Octets → Bool
  | [] => pos == s.endPos
  | b::bs =>
    if h : pos = s.endPos then false else
      let lo := pos.next h
      if h' : lo = s.endPos then false else
        pos.get h == EvmLang.hexHi b && lo.get h' == EvmLang.hexLo b &&
          matchesCode s (lo.next h') bs

private theorem matchesCode_iff (s : String.Slice) (pos : s.Pos) (code : EvmLang.Octets) :
    matchesCode s pos code = true ↔ (s.sliceFrom pos).copy.toList = EvmLang.hexChars code := by
  induction code generalizing pos with
  | nil => simp [matchesCode,EvmLang.hexChars]
  | cons b bs ih =>
    rw [matchesCode,EvmLang.hexChars]
    split
    · subst pos; simp
    · rename_i h
      rw [(pos.splits_next_right h).copy_sliceFrom_eq,String.toList_append,
        String.toList_singleton,List.singleton_append]
      dsimp only
      split
      · rename_i h'
        rw [h']
        simp
      · rename_i h'
        rw [((pos.next h).splits_next_right h').copy_sliceFrom_eq]
        simp [ih,and_assoc]

/-- Reuse the producer's code only on an exact spelling match. The size
    check keeps the opening and closing quotes distinct. -/
private def readKnownHex (code : EvmLang.Octets) (s : String) : Option EvmLang.Octets :=
  let body := (s.drop 4).dropEnd 1
  if s.startsWith "hex\"" && s.endsWith "\"" && 5 ≤ s.utf8ByteSize &&
      matchesCode body body.startPos code then some code
  else EvmLang.High.readHex s

private theorem readKnownHex_eq (code : EvmLang.Octets) (s : String) :
    readKnownHex code s = EvmLang.High.readHex s := by
  simp only [readKnownHex]
  split
  · rename_i h
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    have body := (matchesCode_iff _ _ _).mp h.2
    simp only [String.Slice.sliceFrom_startPos] at body
    simp [EvmLang.High.readHex,h.1.1,guard,body,EvmLang.parse_hexChars]
  · rfl

/-- Preserve reduction of the pinned parser for kernel evaluation. Both
    compiled replacements agree on the result and the unconsumed suffix,
    including at zero fuel and on malformed token streams. -/
private def declarations := EvmLang.High.declarations
private def expression := EvmLang.High.expression

@[csimp] private theorem declarations_eq : declarations = Decoded.declarations :=
  Decoded.declarations_eq.symm

@[csimp] private theorem expression_eq : expression = Decoded.expression :=
  Decoded.expression_eq.symm

@[inline] private def tokenBudget (n : Nat) : Option Unit :=
  guard (n ≤ EvmLang.High.maxTokens + 4)

private def fromBody (entryGas : EntryGas) (code : EvmLang.Octets)
    (start : List String) : Option Document := do
  let (fs, tail) ← declarations 1025 start
  let main := match tail with
    | "mut"::"buffer"::"="::"hex\"\""::";"::rest => rest
    | _ => tail
  let (body, []) ← expression EvmLang.High.maxNesting true main | none
  return ⟨fs, body, code, entryGas⟩

/-- The limit applies to the suffix after the four header tokens.
    Comparing the total with the adjusted limit saves a list traversal. -/
@[specialize] private def decodeUsing (readCode : String → Option EvmLang.Octets)
    (text : String) : Option Document := do
  guard (text.utf8ByteSize ≤ EvmLang.High.maxDocumentBytes)
  let (tokens,count) := counted text
  let "evm-lang"::"osaka"::"message"::policy::rest := tokens | none
  let entryGas ← EntryGas.parse policy
  tokenBudget count
  let (code, start) ← match rest with
    | "@code"::"("::s::")"::tail => some (← readCode s, tail)
    | _ => some ([], rest)
  fromBody entryGas code start

private def decode := decodeUsing EvmLang.High.readHex

private theorem decode_eq : decode = EvmLang.High.decode := by
  funext text
  simp only [decode,decodeUsing,tokenBudget,fromBody,counted,tokenize_eq,EvmLang.High.decode,declarations,expression]
  split <;> simp [*,Nat.add_assoc]
  rfl

private theorem decodeKnown_eq (code : EvmLang.Octets) :
    decodeUsing (readKnownHex code) = EvmLang.High.decode := by
  have eq : readKnownHex code = EvmLang.High.readHex := funext (readKnownHex_eq code)
  rw [eq]
  exact decode_eq

/-- Specialize the loop at the element comparison so the code image,
    fee lists, layouts and binder vectors need no per-element dispatch. -/
@[specialize] private def sameList {α : Type} (test : α → α → Bool)
    (xs ys : @& List α) : Bool :=
  match xs, ys with
  | [], [] => true
  | x::xs, y::ys => test x y && sameList test xs ys
  | _, _ => false

private theorem sameList_iff {α : Type} (test : α → α → Bool)
    (ok : ∀ x y, test x y = true ↔ x = y) (xs ys : List α) :
    sameList test xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sameList]
  | cons x xs ih => cases ys <;> simp [sameList,ok,ih]

@[inline] private def items {α : Type} [DecidableEq α] (xs ys : @& List α) : Bool :=
  sameList (fun a b => decide (a = b)) xs ys

private theorem items_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    items xs ys = true ↔ xs = ys :=
  sameList_iff _ (fun _ _ => decide_eq_true_iff) xs ys

/-- Fixed charges dominate long runs of stack instructions. Compare
    their prices directly and retain the complete test for every other
    pair, including mismatched fee kinds and dynamic operands. -/
@[inline] private def sameFee (a b : @& Fee) : Bool :=
  match a,b with
  | .fixed p,.fixed q => p == q
  | _,_ => decide (a = b)

private theorem sameFee_iff (a b : Fee) : sameFee a b = true ↔ a = b := by
  unfold sameFee
  split <;> simp

/- Borrow both trees and visit the continuation last. In particular a
   binding checks its header and value before descending into the body. -/
mutual
private def sameExpr (x y : @& Expr) : Bool :=
  match x,y with
  | .literal a, .literal b => decide (a = b)
  | .var i, .var j => i == j
  | .buffer, .buffer => true
  | .setBuffer a, .setBuffer b => sameExpr a b
  | .bind m ns a b, .bind m' ns' a' b' =>
    m == m' && items ns ns' && sameExpr a a' && sameExpr b b'
  | .assign i a, .assign j b => i == j && sameExpr a b
  | .seq a b, .seq a' b' => sameExpr a a' && sameExpr b b'
  | .tuple xs, .tuple ys => sameArgs xs ys
  | .branch c a b, .branch c' a' b' => sameExpr c c' && sameExpr a a' && sameExpr b b'
  | .andThen a b, .andThen a' b' => sameExpr a a' && sameExpr b b'
  | .orElse a b, .orElse a' b' => sameExpr a a' && sameExpr b b'
  | .loop ks a, .loop ks' a' => items ks ks' && sameExpr a a'
  | .whileDo a b, .whileDo a' b' => sameExpr a a' && sameExpr b b'
  | .forIn i a b, .forIn j a' b' => i == j && sameExpr a a' && sameExpr b b'
  | .exitLoop a, .exitLoop b => sameExpr a b
  | .nextIter, .nextIter => true
  | .builder i a b, .builder j a' b' => i == j && sameExpr a a' && sameExpr b b'
  | .apply n fs xs, .apply n' fs' ys => n == n' && items fs fs' && sameArgs xs ys
  | .invoke i xs, .invoke j ys => i == j && sameArgs xs ys
  | .meter fs a, .meter fs' b => sameList sameFee fs fs' && sameExpr a b
  | _, _ => false
termination_by structural x

private def sameArgs (xs ys : @& List Expr) : Bool :=
  match xs,ys with
  | [], [] => true
  | x::xs, y::ys => sameExpr x y && sameArgs xs ys
  | _, _ => false
termination_by structural xs
end

set_option maxHeartbeats 1500000 in
mutual
private theorem sameExpr_iff (x y : Expr) : sameExpr x y = true ↔ x = y := by
  cases x <;> cases y <;> first
    | exact iff_of_false (by intro h; contradiction) (by intro h; contradiction)
    | simp [sameExpr,sameExpr_iff,sameArgs_iff,items_iff,sameList_iff sameFee sameFee_iff,and_assoc]
termination_by structural x

private theorem sameArgs_iff (xs ys : List Expr) : sameArgs xs ys = true ↔ xs = ys := by
  cases xs <;> cases ys <;> simp [sameArgs,sameExpr_iff,sameArgs_iff]
termination_by structural xs
end

private def sameFunc (a b : @& Func) : Bool :=
  a.name == b.name && items a.params b.params && items a.result b.result && sameExpr a.body b.body

private theorem sameFunc_iff (a b : Func) : sameFunc a b = true ↔ a = b := by
  cases a; cases b
  simp [sameFunc,items_iff,sameExpr_iff,and_assoc]

/-- The successful known-hex path returns the producer's code. Reuse
    it without a second walk. Separate allocations, including fallback
    parses of noncanonical text, still compare every byte. -/
@[inline] private def sameCode (a b : @& EvmLang.Octets) : Bool :=
  withPtrEq a b (fun _ => items a b) ((items_iff a b).mpr)

private def matchesDocument (decoded : Option Document) (d : @& Document) : Bool :=
  match decoded with
  | none => false
  | some a => decide (a.entryGas = d.entryGas) && sameCode a.code d.code &&
    sameList sameFunc a.functions d.functions && sameExpr a.body d.body

/-- Keep the kernel's original comparison and specialize only the compiled
    traversal. The equality covers any decoded tree and parser failure. -/
private def equal (decoded : Option Document) (d : Document) : Bool :=
  decide (decoded = some d)

@[csimp] private theorem equal_eq : equal = matchesDocument := by
  funext decoded d
  unfold equal
  apply Bool.eq_iff_iff.mpr
  cases decoded with
  | none => simp [matchesDocument]
  | some a =>
    cases a; cases d
    simp [matchesDocument,sameCode,withPtrEq,items_iff,sameList_iff sameFunc sameFunc_iff,sameExpr_iff,
      and_assoc,and_left_comm,and_comm]

def roundtrips (d : Document) (text : String) : Bool :=
  equal (decodeUsing (readKnownHex d.code) text) d

/-- No printing hypothesis is required to preserve the decoder's result,
    including rejection of any different document or failed parse. -/
theorem roundtrips_decode (d : Document) (text : String) :
    roundtrips d text = decide (EvmLang.High.decode text = some d) := by
  rw [roundtrips,decodeKnown_eq,equal]

theorem roundtrips_eq (d : Document) (text : String) (printed : d.pretty = text) :
    roundtrips d text = d.roundtrips text printed := by
  rw [roundtrips_decode]
  rfl

section
open EvmLang

private def plainDigit (c : Char) : Bool :=
  c != '"' && !c.isWhitespace && !punctuation c && c.utf8Size == 1

private theorem plain (b : UInt8) :
    plainDigit (EvmLang.hexHi b) = true ∧ plainDigit (EvmLang.hexLo b) = true := by
  have h : ∀ i : Fin 16, plainDigit i.val.digitChar = true := by decide
  exact ⟨h ⟨b.toNat / 16,by have := b.toNat_lt; omega⟩,h ⟨b.toNat % 16,by omega⟩⟩

private theorem hex_width (code : Octets) :
    (String.ofList (hexChars code)).utf8ByteSize = 2 * code.length := by
  induction code with
  | nil => rfl
  | cons b bs ih =>
    have h := plain b
    simp [plainDigit] at h
    rw [hexChars,String.ofList_cons,String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_append,
      String.utf8ByteSize_singleton,String.utf8ByteSize_singleton,h.1.2,h.2.2,ih,List.length_cons]
    omega

private theorem plain_step (c : Char) (p : plainDigit c = true) (out : List String) (s : String) :
    step (out,s,false) c = (out,s.push c,false) := by
  simp [plainDigit] at p
  simp [step,p.1.1.1,p.1.1.2,p.1.2]

private theorem scan_hex (code : Octets) (out : List String) (s : String) :
    (hexChars code).foldl step (out,s,false) =
      (out,s ++ String.ofList (hexChars code),false) := by
  induction code generalizing s with
  | nil => simp [hexChars]
  | cons b bs ih =>
    have h := plain b
    rw [hexChars,List.foldl_cons,List.foldl_cons,plain_step _ h.1,plain_step _ h.2,ih]
    simp only [String.ofList_cons,String.push_eq_append,String.append_assoc]

private theorem read_hex (code : Octets) :
    EvmLang.High.readHex ("hex\"" ++ String.ofList (hexChars code) ++ "\"") = some code := by
  let s := "hex\"" ++ String.ofList (hexChars code) ++ "\""
  have h : s.startsWith "hex\"" && s.endsWith "\"" := by
    rw [Bool.and_eq_true,String.startsWith_string_iff,String.endsWith_eq_endsWith_toSlice,
      String.Slice.endsWith_string_iff]
    constructor
    · exact ⟨(String.ofList (hexChars code) ++ "\"").toList,by simp [s,String.append_assoc]⟩
    · exact ⟨("hex\"" ++ String.ofList (hexChars code)).toList,by simp [s]⟩
  have body : ((s.drop 4).dropEnd 1).copy.toList = hexChars code := by
    rw [String.Slice.toList_copy_dropEnd,String.toList_copy_drop]
    simp [s,show "hex\"".toList = ['h','e','x','"'] from rfl,show "\"".toList = ['"'] from rfl]
  change EvmLang.High.readHex s = some code
  simp [EvmLang.High.readHex,h,guard,body,EvmLang.parse_hexChars]



private def prior (ps : List String) (q : Cursor) : Cursor := (q.1 ++ ps,q.2)

private theorem prior_step (ps : List String) (q : Cursor) (c : Char) :
    step (prior ps q) c = prior ps (step q c) := by
  rcases q with ⟨done,s,b⟩
  cases b
  · by_cases head : (c == '"' && s == "ascii") = true
    · simp only [prior,step,head,Bool.false_eq_true,↓reduceIte]
    · cases ws : c.isWhitespace <;> cases pun : punctuation c <;> cases empty : s.isEmpty <;>
        simp only [prior,step,ws,pun,empty,head,Bool.false_eq_true,↓reduceIte] <;> rfl
  · rfl

private theorem prior_finish (ps : List String) (cs : List Char) (q : Cursor) :
    finish (cs.foldl step (prior ps q)) = ps.reverse ++ finish (cs.foldl step q) := by
  induction cs generalizing q with
  | nil =>
    simp only [List.foldl_nil,finish,prior]
    by_cases h : q.2.1.isEmpty = true <;> simp [h, List.reverse_append,List.append_assoc]
  | cons c cs ih => rw [List.foldl_cons,List.foldl_cons,prior_step,ih]

set_option maxRecDepth 8192 in
private theorem at_code (p : EntryGas) :
    (headerFor p ++ "\n@code(hex\"").toList.foldl step ([],"",false) =
      (["(","@code",p.name,"message","osaka","evm-lang"],"hex\"",false) := by
  cases p <;> rfl

private theorem close_code (s : String) (ps : List String) :
    "\")\n".toList.foldl step (ps,"hex\"" ++ s,false) =
      (")"::("hex\"" ++ s ++ "\"")::ps,"",false) := by
  have h : ("hex\"" ++ s == "ascii") = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have m := congrArg String.toList eq
    rw [String.toList_append,show "hex\"".toList = ['h','e','x','"'] from rfl,
      show "ascii".toList = ['a','s','c','i','i'] from rfl] at m
    cases m
  rw [show "\")\n".toList = ['"',')','\n'] from rfl]
  simp only [List.foldl_cons,List.foldl_nil,step,h]
  rfl


/-- This prefix contributes exactly eight tokens. Neither the byte
    literal nor the line break opens a quoted ASCII string in the body. -/
private def lead (p : EntryGas) (bs : Octets) :=
  headerFor p ++ "\n@code(hex\"" ++ String.ofList (hexChars bs) ++ "\")\n"

private theorem leading (p : EntryGas) (bs : Octets) (body : String) :
    tokenize (lead p bs ++ body) =
      "evm-lang" :: "osaka" :: "message" :: p.name :: "@code" :: "(" ::
        ("hex\"" ++ String.ofList (hexChars bs) ++ "\"") :: ")" :: tokenize body := by
  rw [tokenize,lead,String.toList_append,String.toList_append,String.toList_append,
    List.foldl_append,List.foldl_append,List.foldl_append,at_code,String.toList_ofList,scan_hex,close_code]
  let done := [")","hex\"" ++ String.ofList (hexChars bs) ++ "\"","(","@code",
    p.name,"message","osaka","evm-lang"]
  exact prior_finish done body.toList ([],"",false)

private def headerBytes (p : EntryGas) : Nat :=
  match p with
  | .evm64 => (headerFor .evm64 ++ "\n@code(hex\"").utf8ByteSize
  | .unrestricted => (headerFor .unrestricted ++ "\n@code(hex\"").utf8ByteSize

/-- A byte offset into the original file. The boundary proof lets the
    scanner continue in place without copying the remaining text. -/
private def atBody (d : Document) : String.Pos.Raw :=
  ⟨headerBytes d.entryGas + 2 * d.code.length + "\")\n".utf8ByteSize⟩

private theorem atBody_eq (d : Document) :
    atBody d = (lead d.entryGas d.code).rawEndPos := by
  apply String.Pos.Raw.ext
  rw [String.byteIdx_rawEndPos,lead,String.utf8ByteSize_append,
    String.utf8ByteSize_append,hex_width]
  cases d with | mk fs body code p => cases p <;> rfl

private def beginBody (d : Document) (text : String) (pi : d.pretty = text)
    (nonempty : d.code.isEmpty = false) : text.Pos :=
  ⟨atBody d, by
    obtain ⟨t,h⟩ := Emission.pretty_starts_code d nonempty
    rw [atBody_eq,← pi,h]
    exact String.Pos.Raw.IsValid.append_right String.Pos.Raw.isValid_rawEndPos t⟩

private theorem splitBody (d : Document) (text : String) (pi : d.pretty = text)
    (nonempty : d.code.isEmpty = false) :
    text = lead d.entryGas d.code ++ (text.sliceFrom (beginBody d text pi nonempty)).copy := by
  obtain ⟨u,hu⟩ := Emission.pretty_starts_code d nonempty
  have h : (beginBody d text pi nonempty).Splits (lead d.entryGas d.code) u :=
    ⟨pi.symm.trans hu,atBody_eq d⟩
  rw [h.copy_sliceFrom_eq]
  exact h.eq_append

private def scanBody (text : String) (pos : text.Pos) : List String × Nat :=
  restore (consume text pos pos (String.Pos.le_refl _) [] false) [] 0

private theorem scanBody_eq (text : String) (pos : text.Pos) :
    scanBody text pos = counted (text.sliceFrom pos).copy := by
  simp [scanBody,restore_eq,counted,consume_eq,extract_self,tokenize]
  rw [← List.length_reverse,consume_eq,extract_self]

/-- Consume the known prefix by its proved spelling and scan the
    remainder normally. Keep both the file size and token limits. -/
private def issued (d : Document) (text : String) (pi : d.pretty = text)
    (nonempty : d.code.isEmpty = false) : Option Document := do
  guard (text.utf8ByteSize ≤ EvmLang.High.maxDocumentBytes)
  let (tokens,count) := scanBody text (beginBody d text pi nonempty)
  tokenBudget (count + 8)
  fromBody d.entryGas d.code tokens

private theorem issued_eq (d : Document) (text : String) (pi : d.pretty = text)
    (nonempty : d.code.isEmpty = false) :
    issued d text pi nonempty = EvmLang.High.decode text := by
  have t := splitBody d text pi nonempty
  have leadEq := congrArg tokenize t
  rw [leading] at leadEq
  have entry : EntryGas.parse d.entryGas.name = some d.entryGas := by
    cases d.entryGas <;> rfl
  rw [issued,scanBody_eq,← decode_eq,decode,decodeUsing]
  simp only [counted,leadEq,List.length_cons,entry,read_hex]
  simp only [Option.bind_eq_bind,Option.bind_some,
    show ∀ k : Nat, k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 8 from fun _ => rfl]

/-- Only an equality with this document's canonical rendering authorizes
    the specialized check. Raw inputs still use the general decoder. -/
def printedRoundtrip (d : Document) (text : String) (_pi : d.pretty = text) : Bool :=
  roundtrips d text

private def published (d : Document) (text : String) (pi : d.pretty = text) : Bool :=
  if h : d.code.isEmpty = false then equal (issued d text pi h) d else roundtrips d text

@[csimp] private theorem printedRoundtrip_eq : printedRoundtrip = published := by
  funext d text pi
  unfold published printedRoundtrip
  split
  · rw [issued_eq,equal,roundtrips_decode]
  · rfl

end

def parseRaw (text : String) : Option Document := do
  let d ← decode text
  guard ((Emission.texts d true).1 == text)
  return d

theorem parseRaw_eq (text : String) : parseRaw text = EvmLang.High.parseRaw text := by
  simp only [parseRaw,EvmLang.High.parseRaw,decode_eq,← Emission.pretty_texts]

end Decompiler.High.Scanned
