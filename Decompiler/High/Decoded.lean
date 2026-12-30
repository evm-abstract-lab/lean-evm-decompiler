import Batteries.Tactic.OpenPrivate
import EvmLang.Codec

/-!
Fast paths for frequent tokens in the pinned structured language. A local
reference normally incurs literal parsing, two character lists for its
index and a temporary string for the digits. Read the digits directly,
reuse closed primitive names and layouts, and fall back to the original
atom parser whenever the shortcut is inconclusive.

The two public equalities include parser failures and the exact token
suffix at every depth. The private grammar functions below thread the
specialized readers through nested expressions and declaration bodies.
-/
namespace Decompiler.High.Decoded
open EvmLang.High
open private EvmLang.High.decimal EvmLang.High.readIndex EvmLang.High.readLocal
  EvmLang.High.atomExpr EvmLang.High.named EvmLang.High.readLiteral EvmLang.High.readUint
  EvmLang.High.expression EvmLang.High.meters EvmLang.High.statements EvmLang.High.single
  EvmLang.High.readHex EvmLang.High.readAscii EvmLang.High.readField EvmLang.High.separated
  EvmLang.High.declarations EvmLang.High.readFee EvmLang.High.readBinders
  EvmLang.High.parens EvmLang.High.readBinder EvmLang.High.atom EvmLang.High.readRange
  EvmLang.High.Statement EvmLang.High.Statement.bind EvmLang.High.Statement.discard
  EvmLang.High.Statement.wrap EvmLang.High.expect EvmLang.High.readParam EvmLang.High.readResult
  EvmLang.High.block EvmLang.High.readFunc EvmLang.High.maxNesting EvmLang.High.maxTokens
  from EvmLang.Codec

@[inline] private def step (n : Nat) (c : Char) := n * 10 + (c.toNat - '0'.toNat)

/-- A single pass over a suffix, with no intermediate digit list. -/
private def digits (s : String) (pos : s.Pos) (n : Nat) : Option Nat :=
  if h : pos = s.endPos then some n else
  let c := pos.get h
  if c.isDigit then digits s (pos.next h) (step n c)
  else none
termination_by pos

private theorem digits_eq (s : String) (pos : s.Pos) (n : Nat) :
    digits s pos n =
      let ds := (s.sliceFrom pos).copy.toList
      if ds.all Char.isDigit then some (ds.foldl step n) else none := by
  rw [digits]
  split
  · subst pos; simp
  · rename_i h
    rw [(pos.splits_next_right h).copy_sliceFrom_eq,String.toList_append,
      String.toList_singleton,List.singleton_append]
    simp only [List.all_cons, List.foldl_cons, Bool.and_eq_true]
    split
    · rename_i h'
      simp only [h', true_and]
      exact digits_eq s (pos.next h) _
    · rename_i h'
      simp [h']
termination_by pos

private def decimalAt (s : String) (pos : s.Pos) : Option Nat :=
  if pos = s.endPos then none else digits s pos 0

private theorem decimalAt_eq (s : String) (pos : s.Pos) :
    decimalAt s pos = EvmLang.High.decimal (s.sliceFrom pos).copy := by
  rw [decimalAt,digits_eq]
  simp [EvmLang.High.decimal, guard]
  split <;> simp_all <;> first | rfl | (split <;> rfl)

private def localIndex (s : String) : Option Nat :=
  if h : s.startPos = s.endPos then none
  else if s.startPos.get h == 'x' then decimalAt s (s.startPos.next h)
  else none

private theorem localIndex_eq : localIndex = EvmLang.High.readLocal := by
  funext s
  rw [localIndex, EvmLang.High.readLocal, EvmLang.High.readIndex]
  split
  · rename_i h
    simp_all
  · rename_i h
    have hs := congrArg String.toList (s.startPos.splits_next_right h).copy_sliceFrom_eq
    simp at hs
    rw [hs,decimalAt_eq]
    simp only [guard,String.ofList_toList]
    split <;> simp only [bind,pure,Option.bind] <;> rfl

private abbrev Reader := List String → Option (Expr × List String)

/-- Only used in the proof that no reserved spelling takes precedence. -/
private def simple (s : String) : Bool := s.front == 'x' || s.front.isDigit

private theorem simple_atom (read body : Reader) (s : String) (rest : List String)
    (h : simple s = true) :
    EvmLang.High.atomExpr read body (s :: rest) = EvmLang.High.named read s rest := by
  rw [EvmLang.High.atomExpr]
  · split
    · rename_i eq
      simp only [Bool.or_eq_true,beq_iff_eq] at eq
      rcases eq with rfl | rfl <;> contradiction
    · split
      · rename_i eq
        simp only [Bool.or_eq_true,beq_iff_eq] at eq
        rcases eq with rfl | rfl <;> contradiction
      · rfl
  all_goals intros; subst s; contradiction

private theorem simple_literal (s : String) (h : simple s = true) :
    EvmLang.High.readLiteral s = (do return .uint (← EvmLang.High.readUint s)) := by
  have t : (s == "true") = false := by
    rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
    rintro rfl
    contradiction
  have f : (s == "false") = false := by
    rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
    rintro rfl
    contradiction
  have hx : s.startsWith "hex\"" = false := by
    rw [Bool.eq_false_iff, ne_eq, String.startsWith_string_iff]
    rintro ⟨cs, e⟩
    simp only [simple, String.front_eq, String.front?_eq, ← e] at h
    contradiction
  have ha : s.startsWith "ascii\"" = false := by
    rw [Bool.eq_false_iff, ne_eq, String.startsWith_string_iff]
    rintro ⟨cs, e⟩
    simp only [simple, String.front_eq, String.front?_eq, ← e] at h
    contradiction
  simp only [EvmLang.High.readLiteral,t,f,EvmLang.High.readHex,EvmLang.High.readAscii,
    hx,ha,Bool.false_and,Bool.false_eq_true,ite_false,guard]
  rfl

@[inline] private def varOrAssign (read : Reader) (n : Nat) (tokens : List String) :
    Option (Expr × List String) := do
  if let "="::start := tokens then
    let (rhs, final) ← read start
    return (.assign n rhs, final)
  return (.var n, tokens)

private theorem local_shape {s : String} {n : Nat} (h : EvmLang.High.readLocal s = some n) :
    ∃ cs, s.toList = 'x' :: cs := by
  simp only [EvmLang.High.readLocal,EvmLang.High.readIndex] at h
  cases hs : s.toList with
  | nil => rw [hs] at h; contradiction
  | cons c cs =>
    rw [hs] at h
    by_cases he : c = 'x'
    · exact ⟨cs,by rw [he]⟩
    · simp only [guard,beq_iff_eq,he,ite_false] at h
      contradiction

private theorem local_atom (read body : Reader) (s : String) (rest : List String) (n : Nat)
    (h : EvmLang.High.readLocal s = some n) :
    EvmLang.High.atomExpr read body (s :: rest) = varOrAssign read n rest := by
  obtain ⟨cs, hs⟩ := local_shape h
  have simpleX : simple s = true := by
    simp only [simple,String.front_eq,String.front?_eq,hs]
    rfl
  have noNum : EvmLang.High.decimal s = none := by
    simp only [EvmLang.High.decimal, hs]
    rfl
  have noUint : EvmLang.High.readUint s = none := by
    simp only [EvmLang.High.readUint, hs, noNum, guard]
    split
    · rename_i bad
      have := (List.cons.inj bad).1
      contradiction
    · split <;> rfl
  rw [simple_atom read body s rest simpleX]
  delta EvmLang.High.named
  rw [simple_literal s simpleX, noUint]
  simp only [h,bind,Option.bind]
  rfl

private theorem decimal_first {s : String} {n : Nat} (h : EvmLang.High.decimal s = some n) :
    s.front.isDigit = true := by
  rw [EvmLang.High.decimal] at h
  cases hs : s.toList with
  | nil => rw [hs] at h; contradiction
  | cons c cs =>
    simp only [String.front_eq,String.front?_eq,hs]
    change c.isDigit = true
    by_cases digit : c.isDigit = true
    · exact digit
    · simp only [hs,guard,List.all_cons,Bool.and_eq_true,digit] at h
      contradiction

private theorem digit_atom (read body : Reader) (s : String) (rest : List String) (n : Nat)
    (len : s.length ≤ 5) (h : EvmLang.High.decimal s = some n) (small : n < 65536) :
    EvmLang.High.atomExpr read body (s :: rest) = some (.literal (.uint (.ofNat n)), rest) := by
  have alnum : simple s = true := by simp only [simple,decimal_first h,Bool.or_true]
  have fits : n < EvmSemantics.UInt256.size := Nat.lt_trans small (by decide)
  have num : EvmLang.High.readUint s = some (.ofNat n) := by
    unfold EvmLang.High.readUint
    split
    · rename_i cs bad
      rw [EvmLang.High.decimal, bad] at h
      contradiction
    · simp only [String.length_toList, len, h, guard, ite_true]
      simp [small, fits]
  rw [simple_atom read body s rest alnum]
  delta EvmLang.High.named
  rw [simple_literal s alnum, num]
  rfl

private def decimal (s : String) := decimalAt s s.startPos

private theorem decimal_eq : decimal = EvmLang.High.decimal := by
  funext s
  simp [decimal,decimalAt_eq]

/-- Bound speculation on malformed tokens such as a huge sequence of
    digits followed by a bad character. Longer tokens keep the codec's
    validate-before-accumulate behavior and all of its original limits. -/
private def maxShortChars := 20

/-- Form callbacks for the general parser only on its branch. The
    specialized atom reader can parse leaves without either closure. -/
@[noinline, specialize] private def fallback (read body : Reader) (tokens : List String) :=
  EvmLang.High.atomExpr read body tokens

/-- The opening parenthesis has already matched. Keep the codec's entire
    argument grammar, including its fuel limit and failure cases. -/
@[specialize] private def application (read : Reader) (op : String) (fields : List EvmLang.Field)
    (xs : List String) : Option (Expr × List String) := do
  let (args, tail) ← EvmLang.High.separated read ")" 4096 xs
  return (.apply op fields args, tail)

/-- Match the punctuation before comparing primitive names. Closed
    spellings let the kernel check name resolution, fields and signatures
    once. Other prefixes go to the original atom parser. -/
@[specialize] private def prefixed (read body : Reader) :
    List String → String → Option (Expr × List String)
  | rest@("("::x::")"::tail), "@use" => do
    if x.length ≤ maxShortChars then
      if let some n := localIndex x then return (.var n, tail)
    fallback read body ("@use"::rest)
  | "("::")"::tail, "evm.caller" => some (.apply "evm.caller" [] [], tail)
  | "("::")"::tail, "evm.callvalue" => some (.apply "evm.callvalue" [] [], tail)
  | "("::")"::tail, "evm.calldatasize" => some (.apply "evm.calldatasize" [] [], tail)
  | "("::")"::tail, "evm.calldata" => some (.apply "evm.calldata" [] [], tail)
  | "("::")"::tail, "evm.returndatasize" => some (.apply "evm.returndatasize" [] [], tail)
  | "("::")"::tail, "evm.returndata" => some (.apply "evm.returndata" [] [], tail)
  | "("::xs, "overlay" => application read "overlay" [] xs
  | "("::xs, "slice_zero_padded" => application read "slice_zero_padded" [] xs
  | "("::xs, "abi.head" => application read "abi.head" [] xs
  | "("::xs, "bool.word" => application read "bool.word" [] xs
  | "("::xs, "slice" => application read "slice" [] xs
  | "("::xs, "evm.sload" => application read "evm.sload" [] xs
  | "("::xs, "evm.calldataload" => application read "evm.calldataload" [] xs
  | "<"::"address"::">"::"("::xs, "cast" => application read "cast" [.address] xs
  | "<"::"uint256"::">"::"("::xs, "unpack_bytes" => application read "unpack_bytes" [.uint 256] xs
  | "<"::"uint256"::">"::"("::xs, "pack_bytes" => application read "pack_bytes" [.uint 256] xs
  | rest, s => fallback read body (s::rest)

private theorem startsWith_eq (s t : String) :
    s.startsWith t = t.toList.isPrefixOf s.toList := by
  apply Bool.eq_iff_iff.mpr
  rw [String.startsWith_string_iff, List.isPrefixOf_iff_prefix]

private theorem uint256Fields (xs : List String) :
    EvmLang.High.separated (EvmLang.High.atom EvmLang.High.readField) ">" 4096
      ("uint256"::">"::xs) = some ([.uint 256], xs) := by
  have rest : ("uint256".drop 4).toString = "256" := by
    apply String.toList_inj.mp
    simp
  rw [EvmLang.High.separated]
  simp only [EvmLang.High.atom, EvmLang.High.readField, startsWith_eq, rest]
  rfl

private theorem prefixed_eq (read body : Reader) (rest : List String) (s : String) :
    prefixed read body rest s = EvmLang.High.atomExpr read body (s::rest) := by
  unfold prefixed
  split
  · rename_i x tail
    rw [localIndex_eq, fallback, EvmLang.High.atomExpr]
    split
    · cases EvmLang.High.readLocal x <;> rfl
    · rfl
  rotate_right -- the catch-all case
  · rfl
  -- Expose the literal tests in `named` and reduce the closed prefix.
  -- The remaining call to `separated read` is identical on both sides.
  all_goals
    conv => rhs; whnf
    simp only [EvmLang.High.readLiteral, EvmLang.High.readHex, EvmLang.High.readAscii,
      startsWith_eq, uint256Fields]
    rfl

@[specialize] private def atom (read body : Reader) : Reader
  | [] => none
  | s::rest => do
    if s.length ≤ maxShortChars then
      if let some n := localIndex s then return ← varOrAssign read n rest
      if s.length ≤ 5 then
        if let some n := decimal s then
          if n < 65536 then return (.literal (.uint (.ofNat n)),rest)
    prefixed read body rest s

private theorem atom_eq (read body : Reader) :
    atom read body = EvmLang.High.atomExpr read body := by
  funext tokens
  cases tokens with
  | nil => rfl
  | cons s rest =>
    rw [atom,localIndex_eq,decimal_eq,prefixed_eq]
    split
    · split
      · rename_i n h
        exact (local_atom read body s rest n h).symm
      · split
        · rename_i h
          split
          · rename_i n eq
            split
            · rename_i hn
              exact (digit_atom read body s rest n h eq hn).symm
            · rfl
          · rfl
        · rfl
    · rfl

private def binder (s : String) : Option (Option Nat) :=
  if s == "_" then some none
  else if s.length ≤ maxShortChars then some <$> localIndex s
  else some <$> EvmLang.High.readLocal s

private theorem binder_eq : binder = EvmLang.High.readBinder := by
  funext s
  simp only [binder,localIndex_eq,ite_self,EvmLang.High.readBinder]

private def binders (tokens : List String) : Option (List (Option Nat) × List String) := do
  if let "("::name::")"::tail := tokens then
    let (start,n) ← EvmLang.High.readRange name
    return ((List.range n).map (fun i => some (start+i)), tail)
  if tokens.head? == some "(" then EvmLang.High.parens (EvmLang.High.atom binder) tokens
  else
    let (name, rest) ← EvmLang.High.atom binder tokens
    return ([name], rest)

private theorem binders_eq : binders = EvmLang.High.readBinders := by
  funext tokens
  unfold binders EvmLang.High.readBinders
  rw [binder_eq]
  rfl

private def fee : List String → Option (Fee × List String)
  | [] => none
  | s :: rest => do
    if s.length ≤ maxShortChars then
      if let some n := decimal s then return (.fixed n, rest)
    EvmLang.High.readFee (s :: rest)

private theorem fee_eq : fee = EvmLang.High.readFee := by
  funext tokens
  cases tokens with
  | nil => rfl
  | cons s rest =>
    rw [fee,decimal_eq]
    split
    · split
      · rename_i n h
        have start := decimal_first h
        rw [EvmLang.High.readFee]
        · rw [h]; rfl
        all_goals intros; subst s; contradiction
      · rfl
    · rfl

/-- Keep the original meter budget, ordering and nesting. Only the
    fixed decimal fee reader above changes. -/
@[specialize] private def meters (read : Reader) : Nat → List (List Fee) → Reader
  | 0, _, "@gas"::_ => none
  | fuel+1, pending, "@gas"::rest => do
    let (fees, tail) ← EvmLang.High.parens fee rest
    meters read fuel (fees::pending) tail
  | _, pending, tokens => do
    let (value, tail) ← read tokens
    return (pending.foldl (fun inner fees => .meter fees inner) value, tail)

private theorem meters_eq (read : Reader) (fuel : Nat) :
    meters read fuel = EvmLang.High.meters read fuel := by
  induction fuel with
  | zero =>
    funext pending tokens
    unfold meters
    split <;> first | contradiction | (rw [EvmLang.High.meters] <;> assumption)
  | succ fuel ih =>
    funext pending tokens
    unfold meters
    split
    · contradiction
    · rename_i eq
      cases Nat.succ.inj eq
      rw [EvmLang.High.meters]
      simp only [fee_eq,ih]
    · rw [EvmLang.High.meters] <;> assumption

@[inline] private def single (read body : Reader) : Reader := meters (atom read body) 2048 []

private theorem single_eq (read body : Reader) :
    single read body = EvmLang.High.single read body := by
  rw [single, meters_eq, atom_eq]
  rfl

/-- Thread the atom and binder readers through the original flat block
    grammar. The pending statements and their folding order are unchanged. -/
@[specialize] private def statements (read blockBody : Reader) : Nat → List EvmLang.High.Statement → Reader
  | 0, _, _ => none
  | fuel+1, pending, "set"::left::"="::right::";"::rest => do
    let (a,n) ← EvmLang.High.readRange left
    let (b,m) ← EvmLang.High.readRange right
    guard (m == n && (a+n ≤ b || b+n ≤ a))
    let moves := (List.range n).foldl (fun out i =>
      EvmLang.High.Statement.discard (.assign (a+i) (.var (b+i))) :: out) pending
    statements read blockBody fuel moves rest
  | fuel+1, pending, head::rest => do
    if head == "let" || head == "mut" || head == "@inline" then
      let (names, tail) ← binders rest
      let (value, stop) ← read (← EvmLang.High.expect "=" tail)
      let start ← EvmLang.High.expect ";" stop
      return ← statements read blockBody fuel
        (EvmLang.High.Statement.bind (head == "mut") names value::pending) start
    let (first, tail) ← single read blockBody (head::rest)
    if let ";"::start := tail then
      return ← statements read blockBody fuel (EvmLang.High.Statement.discard first::pending) start
    return (pending.foldl EvmLang.High.Statement.wrap first,tail)
  | _+1, _, [] => none

private theorem statements_eq (read body : Reader) (fuel : Nat) :
    statements read body fuel = EvmLang.High.statements read body fuel := by
  induction fuel with
  | zero => funext pending tokens; rfl
  | succ fuel ih =>
    funext pending tokens
    unfold statements
    split
    · contradiction
    · rename_i eq
      cases Nat.succ.inj eq
      rw [EvmLang.High.statements]
      simp only [ih]
    · rename_i eq
      cases Nat.succ.inj eq
      rw [EvmLang.High.statements]
      · simp only [binders_eq,single_eq,ih]
        rfl
      · assumption
    · rfl

/-- Use the fixed nesting and block budgets for each recursive read. -/
def expression : Nat → Bool → Reader
  | 0, _, _ => none
  | fuel+1, allowSeq, tokens =>
    let read := expression fuel false
    let body := expression fuel true
    if allowSeq then statements read body EvmLang.High.maxTokens [] tokens else single read body tokens

theorem expression_eq : expression = EvmLang.High.expression := by
  funext fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext allowSeq tokens
    rw [expression, EvmLang.High.expression, ih]
    dsimp only
    rw [statements_eq, single_eq]

/-- Apply the same reader to function bodies and the main expression. -/
def declarations : Nat → List String → Option (List Func × List String)
  | 0, _ => none
  | fuel+1, "fn"::name::rest => do
    let (params, tail) ← EvmLang.High.parens EvmLang.High.readParam rest
    let (ks, start) ← EvmLang.High.readResult tail
    let (value, stop) ← EvmLang.High.block (expression EvmLang.High.maxNesting true) start
    let (more, final) ← declarations fuel stop
    return (⟨← EvmLang.High.readFunc name, params, ks, value⟩::more, final)
  | _+1, tokens => some ([], tokens)

theorem declarations_eq : declarations = EvmLang.High.declarations := by
  funext fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext tokens
    unfold declarations
    split
    · contradiction
    · rename_i eq
      cases Nat.succ.inj eq
      rw [EvmLang.High.declarations]
      simp only [expression_eq,ih]
    · rw [EvmLang.High.declarations] <;> assumption

end Decompiler.High.Decoded
