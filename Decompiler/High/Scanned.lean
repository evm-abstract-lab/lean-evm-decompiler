import Decompiler.High.Emission

/-!
Read the checked language directly from a string. The decoder in the
pinned codec first allocates a list of every character. Here we fuse
that list with its consumer. The proofs compare arbitrary input strings,
including malformed ones and quoted strings containing punctuation.
-/
namespace Decompiler.High.Scanned
open EvmLang.High
open private EvmLang.High.decode EvmLang.High.tokenize EvmLang.High.maxDocumentBytes
  EvmLang.High.maxTokens EvmLang.High.maxNesting EvmLang.High.readHex
  EvmLang.High.declarations EvmLang.High.expression from EvmLang.Codec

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

private def punctuation (c : Char) : Bool :=
  c == '(' || c == ')' || c == '{' || c == '}' || c == ',' || c == ';' ||
  c == '<' || c == '>' || c == ':'

private theorem punctuation_eq (c : Char) :
    punctuation c = "(){},;<>:".toList.contains c := by
  change punctuation c = ['(',')','{','}',',',';','<','>',':'].contains c
  apply Bool.eq_iff_iff.mpr
  simp [punctuation,or_assoc]

/-- Retain the shared literal for a punctuation token. -/
private def mark (c : Char) : String :=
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
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true]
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

/-- Pass the cursor fields separately so the hot loop does not allocate
    a pair for every character. The suffix proof covers arbitrary UTF-8
    text, including unterminated quoted literals. -/
private def consume (s : String) (pos : s.Pos) (done : List String)
    (current : String) (quoted : Bool) : List String :=
  if h : pos = s.endPos then finish (done,current,quoted)
  else
    let c := pos.get h
    let next := pos.next h
    if quoted then consume s next done (current.push c) (if c == '"' then false else true)
    else if c == '"' && current == "ascii" then consume s next done (current.push c) true
    else if c.isWhitespace || punctuation c then
      let done := if current.isEmpty then done else current::done
      consume s next (if c.isWhitespace then done else mark c::done) "" false
    else consume s next done (current.push c) false
termination_by pos

private theorem consume_eq (s : String) (pos : s.Pos) (done : List String)
    (current : String) (quoted : Bool) :
    consume s pos done current quoted =
      finish ((s.sliceFrom pos).copy.toList.foldl step (done,current,quoted)) := by
  rw [consume]
  split
  · subst pos; simp
  · rename_i h
    rw [(pos.splits_next_right h).copy_sliceFrom_eq,String.toList_append,
      String.toList_singleton,List.singleton_append,List.foldl_cons]
    simp only [step]
    split
    · exact consume_eq s (pos.next h) _ _ _
    · split
      · exact consume_eq s (pos.next h) _ _ _
      · split <;> exact consume_eq s (pos.next h) _ _ _
termination_by pos

def stream (s : String) : List String := consume s s.startPos [] "" false

/-- Keep structural list recursion for reduction of concrete files in
    the kernel. The compiled traversal can consume the string directly.
    This compiler simplification is an equality on the entire function. -/
@[csimp] theorem tokenize_eq_stream : tokenize = stream := by
  funext s
  simp [stream,consume_eq,tokenize]

/-- Factor out just the token supplier. Both declarations and expressions
    go through the original grammar, with its size, nesting and token limits.
    A change to this boundary must still pass `decode_eq`. -/
private def decodeUsing (scan : String → List String) (text : String) : Option Document := do
  guard (text.utf8ByteSize ≤ EvmLang.High.maxDocumentBytes)
  let "evm-lang"::"osaka"::"message"::policy::rest := scan text | none
  let entryGas ← EntryGas.parse policy
  guard (rest.length ≤ EvmLang.High.maxTokens)
  let (code, start) ← match rest with
    | "@code"::"("::s::")"::tail => some (← EvmLang.High.readHex s, tail)
    | _ => some ([], rest)
  let (fs, tail) ← EvmLang.High.declarations 1025 start
  let main := match tail with
    | "mut"::"buffer"::"="::"hex\"\""::";"::rest => rest
    | _ => tail
  let (body, []) ← EvmLang.High.expression EvmLang.High.maxNesting true main | none
  return ⟨fs, body, code, entryGas⟩

private def decode := decodeUsing tokenize

private theorem decode_eq : decode = EvmLang.High.decode := by
  have eq : tokenize = EvmLang.High.tokenize := funext tokenize_eq
  rw [decode,eq]
  rfl

def roundtrips (d : Document) (text : String) : Bool :=
  decide (decode text = some d)

theorem roundtrips_eq (d : Document) (text : String) (printed : d.pretty = text) :
    roundtrips d text = d.roundtrips text printed := by
  rw [roundtrips,decode_eq]
  rfl

def parseRaw (text : String) : Option Document := do
  let d ← decode text
  guard ((Emission.texts d true).1 == text)
  return d

theorem parseRaw_eq (text : String) : parseRaw text = EvmLang.High.parseRaw text := by
  rw [parseRaw,decode_eq]
  rfl

end Decompiler.High.Scanned
