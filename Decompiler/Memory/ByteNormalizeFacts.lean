import Decompiler.Memory.ByteNormalize
import Decompiler.Memory.ByteQueryFacts
import Decompiler.Memory.ByteContext

namespace Decompiler.MemoryBytes.ByteNormalize

open EvmSemantics

/-- A normalization preserves failure, length, and all padded bytes. This is
    deliberately stronger than equality only on successful sample inputs. -/
inductive Same : Option Sequence → Option Sequence → Prop
  | failed : Same none none
  | values {left right : Sequence} (same : left.Equivalent right) : Same (some left) (some right)

theorem Same.refl (result : Option Sequence) : Same result result := by
  cases result with
  | none => exact .failed
  | some value => exact .values (.refl value)

theorem Same.trans {a b c : Option Sequence} (ab : Same a b) (bc : Same b c) : Same a c := by
  cases ab with
  | failed => cases bc; exact .failed
  | values first => cases bc with
    | values second => exact .values (first.trans second)

private theorem equivalent_symm {a b : Sequence} (same : a.Equivalent b) : b.Equivalent a :=
  ⟨same.1.symm,fun i => (same.2 i).symm⟩

private theorem equivalent_of_bytes {a b : Sequence} (same : a.toBytes = b.toBytes) :
    a.Equivalent b := by
  constructor
  · simpa using congrArg ByteArray.size same
  · intro i
    rw [← Sequence.toBytes_at,← Sequence.toBytes_at,same]

theorem Same.of_bytes {a b : Option Sequence}
    (same : a.map Sequence.toBytes = b.map Sequence.toBytes) : Same a b := by
  cases a with
  | none => cases b <;> simp_all [Option.map]; exact .failed
  | some left =>
    cases b with
    | none => simp at same
    | some right => exact .values (equivalent_of_bytes (by simpa using same))

theorem Same.bytes {a b : Option Sequence} (same : Same a b) :
    a.map Sequence.toBytes = b.map Sequence.toBytes := by
  cases same with
  | failed => rfl
  | values h =>
    simp only [Option.map_some]
    congr 1
    apply Proof.Memory.bytes_ext (by simpa using h.1)
    intro i _
    simpa only [Sequence.toBytes_at] using h.2 i

private theorem concat_equiv {a b x y : Sequence} (left : a.Equivalent x)
    (right : b.Equivalent y) : (a.concat b).Equivalent (x.concat y) := by
  constructor
  · simp only [Sequence.concat,left.1,right.1]
  · intro i
    change (if i < a.size+b.size then (if i < a.size then a.at i else b.at (i-a.size)) else 0) =
      (if i < x.size+y.size then (if i < x.size then x.at i else y.at (i-x.size)) else 0)
    simp only [left.1,right.1,left.2,right.2]

private theorem slice_equiv {a b : Sequence} (same : a.Equivalent b) (p n : Nat) :
    (a.slice p n).Equivalent (b.slice p n) := by
  constructor
  · rfl
  · intro i
    change (if i < n then a.at (p+i) else 0) = (if i < n then b.at (p+i) else 0)
    rw [same.2]

private theorem write_equiv {a b x y : Sequence} (left : a.Equivalent x)
    (right : b.Equivalent y) (p : Nat) (words : Bool) :
    (a.imageWrite p words b).Equivalent (x.imageWrite p words y) := by
  constructor
  · simp only [Sequence.imageWrite,left.1,right.1]
  · intro i
    rw [ByteQuery.imageWrite_at,ByteQuery.imageWrite_at]
    cases words with
    | false => simp only [Bool.false_eq_true,↓reduceIte,right.1,left.2,right.2]
    | true =>
      simp only [↓reduceIte,right.1]
      cases wordScatterIndex UInt256.size p y.size i <;> simp [left.2,right.2]

theorem Same.concat {a b x y : Option Sequence} (left : Same a x) (right : Same b y) :
    Same (do return (← a).concat (← b)) (do return (← x).concat (← y)) := by
  cases left with
  | failed => exact .failed
  | values first =>
    cases right with
    | failed => exact .failed
    | values second => exact .values (concat_equiv first second)

theorem Same.slice {a b : Option Sequence} (same : Same a b)
    (p n : Option UInt256) :
    Same (do return (← a).slice (← p).toNat (← n).toNat)
      (do return (← b).slice (← p).toNat (← n).toNat) := by
  cases same with
  | failed => exact .failed
  | values h =>
    cases p with
    | none => exact .failed
    | some p =>
      cases n with
      | none => exact .failed
      | some n => exact .values (slice_equiv h p.toNat n.toNat)

theorem Same.query {a b : Option Sequence} (same : Same a b)
    (p n : Option UInt256) :
    Same (do let p ← p; let n ← n; return (← a).slice p.toNat n.toNat)
      (do let p ← p; let n ← n; return (← b).slice p.toNat n.toNat) := by
  cases p with
  | none => exact .failed
  | some p =>
    cases n with
    | none => exact .failed
    | some n =>
      cases same with
      | failed => exact .failed
      | values h => exact .values (slice_equiv h p.toNat n.toNat)

theorem Same.choose {a b x y : Option Sequence} (left : Same a x) (right : Same b y)
    (c : Option UInt256) :
    Same (do if (← c).toNat == 0 then b else a)
      (do if (← c).toNat == 0 then y else x) := by
  cases c with
  | none => exact .failed
  | some c =>
    by_cases zero : c.toNat = 0
    · simpa [zero] using right
    · simpa [zero] using left

theorem Same.write {a b x y : Option Sequence} (left : Same a x) (right : Same b y)
    (p : Option UInt256) (words : Bool) :
    Same (do let old ← a; let p ← p; let data ← b
             guard (!words || data.size % 32 == 0)
             return old.imageWrite p.toNat words data)
      (do let old ← x; let p ← p; let data ← y
          guard (!words || data.size % 32 == 0)
          return old.imageWrite p.toNat words data) := by
  cases left with
  | failed => exact .failed
  | values first =>
    cases p with
    | none => exact .failed
    | some p =>
      cases right with
      | failed => exact .failed
      | @values l r second =>
        by_cases aligned : words = false ∨ r.size%32 = 0
        · simpa [guard,second.1,aligned] using Same.values (write_equiv first second p.toNat words)
        · simpa [guard,second.1,aligned,failure] using Same.failed

theorem choose_sound (env : Environment) (condition : Expr) (yes no : Value) :
    Same ((choose condition yes no).eval env) ((Value.select condition yes no).eval env) := by
  unfold choose
  split
  · rename_i checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨c,hc⟩ := ByteQuery.scalarTotal_sound env.words condition checked.2
    rw [checked.1]
    by_cases zero : c.toNat = 0 <;> simpa [Value.eval,hc,zero] using Same.refl (no.eval env)
  · cases condition with
    | lit n =>
      by_cases zero : n.toNat = 0
      · simpa [Value.eval,Expr.eval,zero] using Same.refl (no.eval env)
      · simpa [Value.eval,Expr.eval,zero] using Same.refl (yes.eval env)
    | ref | unary | binary | ternary | sampledHash | sampledUnary => exact Same.refl _

theorem slice_sound (env : Environment) (value : Value) (offset size : Expr) :
    Same ((slice value offset size).eval env) ((Value.slice value offset size).eval env) := by
  unfold slice
  split
  · rename_i checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨⟨rfl,total⟩,offsetTotal⟩ := checked
    obtain ⟨bytes,evaluated⟩ := ByteQuery.total_sound env value total
    obtain ⟨point,position⟩ := ByteQuery.scalarTotal_sound env.words offset offsetTotal
    simp only [Value.eval,evaluated,position,numeral,Expr.eval]
    apply Same.values
    constructor
    · rfl
    · intro i
      simp [Sequence.zero,Sequence.slice,Sequence.at,show (UInt256.ofNat 0).toNat = 0 from rfl]
  · split
    · rename_i checked
      simp only [Bool.and_eq_true,beq_iff_eq] at checked
      rcases checked with ⟨⟨rfl,known⟩,total⟩
      obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words size total
      cases actual : value.eval env with
      | none => simp [Value.eval,actual]; exact .failed
      | some data =>
        have width := ByteQuery.width_sound known actual hn
        simpa [Value.eval,actual,numeral,Expr.eval,hn,show (UInt256.ofNat 0).toNat = 0 from rfl,← width] using
          Same.values (equivalent_symm (Sequence.slice_whole data))
    · exact Same.refl _

private theorem empty_concat (value : Sequence) :
    value.Equivalent ((Sequence.zero 0).concat value) := by
  constructor
  · simp [Sequence.concat,Sequence.zero]
  · intro i
    by_cases inside : i < value.size <;> simp [Sequence.concat,Sequence.zero,Sequence.at,inside]

private theorem concat_empty (value : Sequence) :
    value.Equivalent (value.concat (Sequence.zero 0)) := by
  constructor
  · simp [Sequence.concat,Sequence.zero]
  · intro i
    by_cases inside : i < value.size <;> simp [Sequence.concat,Sequence.zero,Sequence.at,inside]

theorem append_sound (env : Environment) (left right : Value) :
    Same ((append left right).eval env) ((Value.concat left right).eval env) := by
  unfold append
  split
  · rename_i empty
    have empty : left = .empty := by simpa using empty
    subst left
    cases actual : right.eval env with
    | none => simpa [Value.eval,actual] using Same.failed
    | some data => simpa [Value.eval,actual] using Same.values (empty_concat data)
  · split
    · rename_i empty
      have empty : right = .empty := by simpa using empty
      subst right
      cases actual : left.eval env with
      | none => simpa [Value.eval,actual] using Same.failed
      | some data => simpa [Value.eval,actual] using Same.values (concat_empty data)
    · exact Same.refl _

private theorem overwrite (earlier old data : Sequence) (start : Nat) (words : Bool)
    (size : old.size = data.size) :
    (earlier.imageWrite start words data).Equivalent
      ((earlier.imageWrite start words old).imageWrite start words data) := by
  constructor
  · simp [Sequence.imageWrite,size,Nat.max_assoc]
  · intro i
    rw [ByteQuery.imageWrite_at,ByteQuery.imageWrite_at,ByteQuery.imageWrite_at]
    cases words with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,size]
      split <;> simp_all
    | true =>
      simp only [↓reduceIte,size]
      cases wordScatterIndex UInt256.size start data.size i <;> rfl

theorem write_sound (env : Environment) (previous : Value) (start : Expr)
    (words : Bool) (data : Value) :
    Same ((write previous start words data).eval env)
      ((Value.imageWrite previous start words data).eval env) := by
  cases previous with
  | imageWrite earlier oldStart oldWords oldData =>
    cases known : ByteQuery.width data with
    | none => simp only [write,known]; exact Same.refl _
    | some size =>
      simp only [write,known]
      split
      · rename_i checked
        simp only [Bool.and_eq_true,beq_iff_eq] at checked
        rcases checked with ⟨⟨⟨⟨⟨rfl,rfl⟩,oldWidth⟩,sizeTotal⟩,oldTotal⟩,oldAligned⟩
        obtain ⟨old,oldEval⟩ := ByteQuery.total_sound env oldData oldTotal
        obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words size sizeTotal
        have oldSize := ByteQuery.width_sound oldWidth oldEval hn
        have allowed : oldWords = false ∨ old.size%32 = 0 := by
          cases oldWords with
          | false => exact Or.inl rfl
          | true =>
            right
            exact ByteQuery.wordSized_sound oldData (by simpa using oldAligned) oldEval
        cases first : earlier.eval env with
        | none => simp [Value.eval,first]; exact .failed
        | some original =>
          cases position : oldStart.eval env.words with
          | none => simp [Value.eval,first,position]; exact .failed
          | some p =>
            cases actual : data.eval env with
            | none => simp [Value.eval,first,position,actual,oldEval,guard,allowed]; exact .failed
            | some bytes =>
              have dataSize := ByteQuery.width_sound known actual hn
              have equalSize : old.size = bytes.size := oldSize.trans dataSize.symm
              have allowed' : oldWords = false ∨ bytes.size%32 = 0 := by simpa [← equalSize] using allowed
              simpa [Value.eval,first,position,actual,oldEval,guard,allowed,allowed'] using
                Same.values (overwrite original old bytes p.toNat oldWords equalSize)
      · exact Same.refl _
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords | concat | slice | select | imageSlice =>
    cases ByteQuery.width data <;> exact Same.refl _

private theorem direct_query (previous data : Sequence) (start : Nat) :
    data.Equivalent ((previous.imageWrite start false data).slice start data.size) := by
  constructor
  · rfl
  · intro i
    by_cases inside : i < data.size
    · rw [Sequence.slice_at inside,ByteQuery.imageWrite_at]
      simp only [Bool.false_eq_true,↓reduceIte,show start ≤ start+i from Nat.le_add_right _ _,
        Nat.add_sub_cancel_left,inside,and_self,↓reduceIte]
    · simp [Sequence.slice,Sequence.at,inside]

private theorem concat_at (left right : Sequence) (i : Nat) :
    (left.concat right).at i = if i < left.size then left.at i else right.at (i-left.size) := by
  by_cases inside : i < left.size+right.size
  · simp only [Sequence.concat,Sequence.at,inside,↓reduceIte]
  · have after : ¬i < left.size := by omega
    have outside : ¬i-left.size < right.size := by omega
    simp [Sequence.concat,Sequence.at,inside,after,outside]

private theorem partition_sequence (previous data written : Sequence) (query count destination : Nat)
    (linear : ∀ i, written.at i =
      if destination ≤ i ∧ i-destination < data.size then data.at (i-destination) else previous.at i)
    (overlap : max query destination < min (query+count) (destination+data.size)) :
    ((previous.slice query (max query destination-query)).concat
      ((data.slice (max query destination-destination)
        (min (query+count) (destination+data.size)-max query destination)).concat
        (previous.slice (min (query+count) (destination+data.size))
          (query+count-min (query+count) (destination+data.size))))).Equivalent (written.slice query count) := by
  let first := max query destination
  let last := min (query+count) (destination+data.size)
  change first < last at overlap
  have firstQuery : query ≤ first := Nat.le_max_left _ _
  have firstDest : destination ≤ first := Nat.le_max_right _ _
  have lastQuery : last ≤ query+count := Nat.min_le_left _ _
  have lastDest : last ≤ destination+data.size := Nat.min_le_right _ _
  have firstChoice : first = query ∨ first = destination := by dsimp [first]; omega
  have lastChoice : last = query+count ∨ last = destination+data.size := by dsimp [last]; omega
  change ((previous.slice query (first-query)).concat
    ((data.slice (first-destination) (last-first)).concat
      (previous.slice last (query+count-last)))).Equivalent (written.slice query count)
  constructor
  · simp only [Sequence.concat,Sequence.slice]
    omega
  · intro i
    by_cases inside : i < count
    · rw [Sequence.slice_at inside,linear,concat_at]
      change (if i < first-query then (previous.slice query (first-query)).at i else
        ((data.slice (first-destination) (last-first)).concat
          (previous.slice last (query+count-last))).at (i-(first-query))) = _
      by_cases leading : i < first-query
      · rw [ite_eq_left leading,Sequence.slice_at leading,ite_eq_right (by omega)]
      · rw [ite_eq_right leading,concat_at]
        change (if i-(first-query) < last-first then
          (data.slice (first-destination) (last-first)).at (i-(first-query)) else
          (previous.slice last (query+count-last)).at (i-(first-query)-(last-first))) = _
        by_cases middle : i-(first-query) < last-first
        · rw [ite_eq_left middle,Sequence.slice_at middle,ite_eq_left (by omega)]
          congr 1
          omega
        · rw [ite_eq_right middle,Sequence.slice_at (by omega),ite_eq_right (by omega)]
          congr 1
          omega
    · have total : first-query+(last-first+(query+count-last)) = count := by omega
      simp [Sequence.at,Sequence.concat,Sequence.slice,total,inside]

private theorem numeral_nat (n : Nat) (small : n < UInt256.size) :
    (UInt256.ofNat n).toNat = n := by
  change n % UInt256.size = n
  exact Nat.mod_eq_of_lt small

private theorem piece_sound {env : Environment} {value : Value} {sequence : Sequence}
    (evaluated : value.eval env = some sequence) (image : Bool) (start size : Nat)
    (small : size < UInt256.size) (position : size ≠ 0 → start < UInt256.size) :
    Same ((piece image value start size).eval env) (some (sequence.slice start size)) := by
  by_cases empty : size = 0
  · subst size
    simp only [piece,beq_self_eq_true,↓reduceIte,Value.eval]
    apply Same.values
    constructor
    · rfl
    · intro i
      simp [Sequence.zero,Sequence.slice,Sequence.at]
  · have position := position empty
    cases image with
    | true =>
      simpa [piece,empty,Value.eval,evaluated,numeral,Expr.eval,
        numeral_nat start position,numeral_nat size small] using
        Same.refl (some (sequence.slice start size))
    | false =>
      simp only [piece,show (size == 0) = false by simpa using empty]
      apply (slice_sound env value (numeral start) (numeral size)).trans
      simpa [Value.eval,evaluated,numeral,Expr.eval,
        numeral_nat start position,numeral_nat size small] using
        Same.refl (some (sequence.slice start size))

/-- A successful split is the exact queried bytes, even when an old or new
    producer is shorter than a surrounding interval. Totality checks are part
    of the actual recognizer and discharge all discarded source evaluations. -/
theorem partition_sound {env : Environment} {image : Value} {start size : Expr}
    {result : Value} (accepted : partition image start size = some result) :
    Same (result.eval env) ((Value.imageSlice image start size).eval env) := by
  cases image with
  | imageWrite previous position words data =>
    simp [partition,Option.bind_eq_some_iff,guard] at accepted
    obtain ⟨length,known,⟨previousTotal,dataTotal,linear⟩,
      q,hq,n,hn,p,hp,m,hm,fits,overlap,_,rfl⟩ := accepted
    obtain ⟨original,originalEval⟩ := ByteQuery.total_sound env previous previousTotal
    obtain ⟨bytes,bytesEval⟩ := ByteQuery.total_sound env data dataTotal
    obtain ⟨qv,qEval,qNat⟩ := constant_sound (env := env.words) hq
    obtain ⟨nv,nEval,nNat⟩ := constant_sound (env := env.words) hn
    obtain ⟨pv,pEval,pNat⟩ := constant_sound (env := env.words) hp
    obtain ⟨mv,mEval,mNat⟩ := constant_sound (env := env.words) hm
    have bytesSize : bytes.size = m := (ByteQuery.width_sound known bytesEval mEval).trans mNat
    have qSmall : q < UInt256.size := by rw [← qNat]; exact qv.val.isLt
    have nSmall : n < UInt256.size := by rw [← nNat]; exact nv.val.isLt
    have mSmall : m < UInt256.size := by rw [← mNat]; exact mv.val.isLt
    let first := max q p
    let last := min (q+n) (p+m)
    change first < last at overlap
    have firstQuery : q ≤ first := Nat.le_max_left _ _
    have firstDest : p ≤ first := Nat.le_max_right _ _
    have lastQuery : last ≤ q+n := Nat.min_le_left _ _
    have lastDest : last ≤ p+m := Nat.min_le_right _ _
    have before := piece_sound originalEval true q (first-q) (by omega) (by intro _; exact qSmall)
    have inside := piece_sound bytesEval false (first-p) (last-first) (by omega) (by intro _; omega)
    have after := piece_sound originalEval true last (q+n-last) (by omega) (by intro nonzero; omega)
    have pair := (append_sound env (piece false data (first-p) (last-first))
      (piece true previous last (q+n-last))).trans (inside.concat after)
    have pieces := (append_sound env (piece true previous q (first-q))
      (append (piece false data (first-p) (last-first))
        (piece true previous last (q+n-last)))).trans (before.concat pair)
    apply pieces.trans
    have allowed : words = false ∨ bytes.size%32 = 0 := by
      cases words with
      | false => exact Or.inl rfl
      | true =>
        right
        have parts : ByteQuery.wordSized data = true ∧
          (bounds position).hi+(bounds length).hi ≤ UInt256.size := by
          simpa [ByteQuery.linear] using linear
        exact ByteQuery.wordSized_sound data parts.1 bytesEval
    have allowedSize : words = false ∨ m%32 = 0 := by simpa [bytesSize] using allowed
    have placement (i : Nat) : (original.imageWrite p words bytes).at i =
        if p ≤ i ∧ i-p < bytes.size then bytes.at (i-p) else original.at i := by
      simpa only [pNat] using ByteQuery.linear_at words original i linear pEval mEval bytesEval known
    have result := partition_sequence original bytes (original.imageWrite p words bytes) q n p
      placement (by simpa only [bytesSize] using overlap)
    simpa [Value.eval,qEval,nEval,pEval,originalEval,bytesEval,guard,allowed,allowedSize,
      qNat,nNat,pNat,bytesSize,first,last] using Same.values result
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords | concat | slice | select | imageSlice =>
    simp [partition] at accepted

theorem queryShape_sound (env : Environment) (image : Value) (start size : Expr) :
    Same ((queryShape image start size).eval env) ((Value.imageSlice image start size).eval env) := by
  cases image with
  | select condition yes no =>
    apply (choose_sound env condition (.imageSlice yes start size) (.imageSlice no start size)).trans
    cases hc : condition.eval env.words with
    | none =>
      cases hp : start.eval env.words <;> cases hn : size.eval env.words <;>
        simp [Value.eval,hc,hp,hn] <;> exact .failed
    | some c =>
      cases hp : start.eval env.words <;> cases hn : size.eval env.words <;>
        by_cases zero : c.toNat = 0 <;> simp [Value.eval,hc,hp,hn,zero] <;> exact Same.refl _
  | imageWrite previous position words data =>
    cases words with
    | true => exact Same.refl _
    | false =>
      simp only [queryShape]
      split
      · rename_i checked
        simp only [Bool.and_eq_true,beq_iff_eq] at checked
        rcases checked with ⟨⟨⟨⟨rfl,known⟩,previousTotal⟩,startTotal⟩,sizeTotal⟩
        obtain ⟨old,oldEval⟩ := ByteQuery.total_sound env previous previousTotal
        obtain ⟨p,hp⟩ := ByteQuery.scalarTotal_sound env.words position startTotal
        obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words size sizeTotal
        cases actual : data.eval env with
        | none => simp [Value.eval,oldEval,hp,hn,actual]; exact .failed
        | some bytes =>
          have width := ByteQuery.width_sound known actual hn
          simpa [Value.eval,oldEval,hp,hn,actual,guard,← width] using
            Same.values (direct_query old bytes p.toNat)
      · exact Same.refl _
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords | concat | slice | imageSlice =>
    exact Same.refl _

theorem query_sound (env : Environment) (image : Value) (start size : Expr) :
    Same ((query image start size).eval env) ((Value.imageSlice image start size).eval env) := by
  have reduced := Same.of_bytes (ByteQuery.prune_query env image start size)
  cases accepted : partition (ByteQuery.prune image start size) start size with
  | none =>
    simpa only [query,accepted,Option.getD_none] using
      (queryShape_sound env (ByteQuery.prune image start size) start size).trans reduced
  | some result =>
    simpa only [query,accepted,Option.getD_some] using (partition_sound accepted).trans reduced

theorem pass_sound (env : Environment) (value : Value) :
    Same ((pass value).eval env) (value.eval env) := by
  induction value with
  | concat left right ih jh =>
    exact (append_sound env (pass left) (pass right)).trans (ih.concat jh)
  | slice value offset size ih =>
    exact (slice_sound env (pass value) offset size).trans (ih.slice _ _)
  | select condition yes no ih jh =>
    exact (choose_sound env condition (pass yes) (pass no)).trans (ih.choose jh _)
  | imageWrite previous start words data ih jh =>
    exact (write_sound env (pass previous) start words (pass data)).trans (ih.write jh _ _)
  | imageSlice image start size ih =>
    exact (query_sound env (pass image) start size).trans (ih.query _ _)
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords => exact Same.refl _

theorem normalizeWithFuel_sound (env : Environment) (fuel : Nat) (value : Value) :
    Same ((normalizeWithFuel fuel value).candidate.eval env) (value.eval env) :=
  Analysis.FixedPoint.iterate_related pass (fun a b => Same (a.eval env) (b.eval env))
    (fun _ => Same.refl _) (fun first second => first.trans second) (pass_sound env) fuel value

theorem normalizeReport_sound (env : Environment) (value : Value) :
    Same ((normalizeReport value).candidate.eval env) (value.eval env) :=
  normalizeWithFuel_sound env (normalizationFuel value) value

theorem normalize_sound (env : Environment) (value : Value) :
    Same ((normalize value).eval env) (value.eval env) :=
  Analysis.FixedPoint.accepted_related pass (fun a b => Same (a.eval env) (b.eval env))
    (fun _ => Same.refl _) (fun first second => first.trans second)
    (pass_sound env) (normalizationFuel value) value

/-- The actual normalization function preserves the optional materialized
    result, including raw source-check failures. No input-state or no-wrap
    assumption is supplied by the caller. -/
theorem normalize_bytes (env : Environment) (value : Value) :
    ((normalize value).eval env).map Sequence.toBytes = (value.eval env).map Sequence.toBytes :=
  (normalize_sound env value).bytes

theorem normalize_resolves {env : Environment} {memory : ByteArray} {offset size : Nat}
    {value : Value} (known : value.Resolves env memory offset size) :
    (normalize value).Resolves env memory offset size := by
  obtain ⟨original,evaluated,length,contents⟩ := known
  have same := normalize_sound env value
  rw [evaluated] at same
  cases computed : (normalize value).eval env with
  | none => rw [computed] at same; cases same
  | some result =>
    rw [computed] at same
    cases same with
    | values equivalent =>
      refine ⟨result,computed,equivalent.1.trans length,?_⟩
      intro i inside
      rw [equivalent.2]
      exact contents i (by simpa only [← equivalent.1] using inside)

theorem additiveUnder_sound (env : SSA.Ref → UInt256) (facts : List Fact)
    (valid : FactsHold env facts) (e : Expr) {value : UInt256}
    (actual : e.eval env = some value) :
    ∃ base, (additiveUnder facts e).1.eval env = some base ∧
      value.toNat = base.toNat+(additiveUnder facts e).2 := by
  fun_induction additiveUnder facts e generalizing value with
  | case1 a n fits baseExpr k shape ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.add) rfl actual
    have same : y = n := by simpa [Expr.eval] using hy.symm
    subst y
    obtain ⟨base,hbase,offset⟩ := ih hx
    simp only [shape] at hbase offset
    refine ⟨base,hbase,?_⟩
    have inside := boundsWith_sound env facts a valid hx
    change (boundsWith facts a).lo ≤ x.toNat ∧ x.toNat ≤ (boundsWith facts a).hi at inside
    change (x.toNat+n.toNat)%UInt256.size = base.toNat+(k+n.toNat)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | case2 a n nowrap => exact ⟨value,actual,by simp⟩
  | case3 n a nonliteral fits baseExpr k shape ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := eval_binary (f := UInt256.add) rfl actual
    have same : x = n := by simpa [Expr.eval] using hx.symm
    subst x
    obtain ⟨base,hbase,offset⟩ := ih hy
    simp only [shape] at hbase offset
    refine ⟨base,hbase,?_⟩
    have inside := boundsWith_sound env facts a valid hy
    change (boundsWith facts a).lo ≤ y.toNat ∧ y.toNat ≤ (boundsWith facts a).hi at inside
    change (n.toNat+y.toNat)%UInt256.size = base.toNat+(k+n.toNat)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | case4 n a nonliteral nowrap => exact ⟨value,actual,by simp⟩
  | case5 => exact ⟨value,actual,by simp⟩

theorem distanceUnder_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {start point : Expr} {offset : Nat} {a b : UInt256}
    (accepted : distanceUnder facts start point = some offset)
    (left : start.eval env = some a) (right : point.eval env = some b) :
    b.toNat = a.toNat+offset := by
  cases known : distance start point with
  | some n =>
    have equal : n = offset := by simpa [distanceUnder,known] using accepted
    subst offset
    exact distance_sound known left right
  | none =>
    generalize ha : additiveUnder facts start = pa
    rcases pa with ⟨abase,x⟩
    generalize hb : additiveUnder facts point = pb
    rcases pb with ⟨bbase,y⟩
    have checked : abase = bbase ∧ x ≤ y ∧ y-x = offset := by
      simpa [distanceUnder,known,ha,hb,guard,Option.bind_eq_some_iff,and_assoc] using accepted
    obtain ⟨av,hav,ax⟩ := additiveUnder_sound env facts valid start left
    obtain ⟨bv,hbv,by_⟩ := additiveUnder_sound env facts valid point right
    simp only [ha,hb] at hav ax hbv by_
    rw [checked.1] at hav
    have same : av = bv := Option.some.inj (hav.symm.trans hbv)
    rw [same] at ax
    change a.toNat = bv.toNat+x at ax
    change b.toNat = bv.toNat+y at by_
    omega

theorem withinUnder_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {offset : Nat} {size total : Expr} {n m : UInt256}
    (checked : withinUnder facts offset size total = true)
    (hn : size.eval env = some n) (hm : total.eval env = some m) :
    offset+n.toNat ≤ m.toNat := by
  simp only [withinUnder,Bool.or_eq_true,decide_eq_true_eq] at checked
  rcases checked with old | narrowed
  · exact within_sound old hn hm
  · have sizeBound := boundsWith_sound env facts size valid hn
    have totalBound := boundsWith_sound env facts total valid hm
    change (boundsWith facts size).lo ≤ n.toNat ∧ n.toNat ≤ (boundsWith facts size).hi at sizeBound
    change (boundsWith facts total).lo ≤ m.toNat ∧ m.toNat ≤ (boundsWith facts total).hi at totalBound
    omega

theorem linearUnder_at {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {start size : Expr} {p n : UInt256}
    {value : Value} {data : Sequence} (words : Bool) (previous : Sequence) (address : Nat)
    (checked : linearUnder facts start size words value = true)
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (evaluated : value.eval env = some data) (known : ByteQuery.width value = some size) :
    (previous.imageWrite p.toNat words data).at address =
      if p.toNat ≤ address ∧ address-p.toNat < data.size then data.at (address-p.toNat)
        else previous.at address := by
  cases words with
  | false => exact Sequence.imageWrite_contiguous previous data p.toNat address
  | true =>
    simp only [linearUnder,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at checked
    have sizeEq := ByteQuery.width_sound known evaluated hn
    have aligned := ByteQuery.wordSized_sound value checked.1 evaluated
    have bp := boundsWith_sound env.words facts start valid hp
    have bn := boundsWith_sound env.words facts size valid hn
    change (boundsWith facts start).lo ≤ p.toNat ∧ p.toNat ≤ (boundsWith facts start).hi at bp
    change (boundsWith facts size).lo ≤ n.toNat ∧ n.toNat ≤ (boundsWith facts size).hi at bn
    have fits : p.toNat+data.size ≤ UInt256.size := by omega
    rw [ByteQuery.imageWrite_at]
    change (match wordScatterIndex UInt256.size p.toNat data.size address with
      | some index => data.at index | none => previous.at address) = _
    rw [ByteQuery.scatter_linear UInt256.size p.toNat data.size address (by decide) (by decide)
      aligned fits]
    by_cases hit : p.toNat ≤ address ∧ address-p.toNat < data.size <;> simp [hit]

theorem disjointUnder_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {position length start size : Expr} {p m q n : UInt256}
    (checked : disjointUnder facts position length start size = true)
    (hp : position.eval env = some p) (hm : length.eval env = some m)
    (hq : start.eval env = some q) (hn : size.eval env = some n) :
    p.toNat+m.toNat ≤ q.toNat ∨ q.toNat+n.toNat ≤ p.toNat := by
  simp only [disjointUnder,Bool.or_eq_true] at checked
  rcases checked with left | right
  · cases gap : distanceUnder facts position start with
    | none => simp [gap] at left
    | some offset =>
      have width : (boundsWith facts length).hi ≤ offset := by simpa [gap] using left
      have distance := distanceUnder_sound valid gap hp hq
      have bound := (boundsWith_sound env facts length valid hm).2
      left
      omega
  · cases gap : distanceUnder facts start position with
    | none => simp [gap] at right
    | some offset =>
      have width : (boundsWith facts size).hi ≤ offset := by simpa [gap] using right
      have distance := distanceUnder_sound valid gap hq hp
      have bound := (boundsWith_sound env facts size valid hn).2
      right
      omega

theorem advanceUnder_sound {env : SSA.Ref → UInt256} {facts : List Fact}
    (valid : FactsHold env facts) {start next : Expr} {count : Nat} {p : UInt256}
    (accepted : advanceUnder facts start count = some next)
    (actual : start.eval env = some p) :
    ∃ q, next.eval env = some q ∧ q.toNat = p.toNat+count := by
  have checked : (boundsWith facts start).hi+count < UInt256.size ∧
      Expr.foldBinary 1 start (numeral count) = next := by
    simpa [advanceUnder,guard,Option.bind_eq_some_iff] using accepted
  obtain ⟨fits,rfl⟩ := checked
  have inside := boundsWith_sound env facts start valid actual
  change (boundsWith facts start).lo ≤ p.toNat ∧ p.toNat ≤ (boundsWith facts start).hi at inside
  have small : count < UInt256.size := by omega
  refine ⟨UInt256.add p (UInt256.ofNat count),?_,?_⟩
  · rw [Expr.eval_foldBinary]
    simp [Expr.eval,Word.binary,numeral,actual]
  · change (p.toNat+count%UInt256.size)%UInt256.size = p.toNat+count
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega)]

private theorem word_add_sub (a b : UInt256) : UInt256.sub (UInt256.add a b) b = a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change ((UInt256.size-b.toNat)+(a.toNat+b.toNat)%UInt256.size)%UInt256.size = a.toNat
  have hb : b.toNat < UInt256.size := b.val.isLt
  have ha : a.toNat < UInt256.size := a.val.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have rearrange : UInt256.size-b.toNat+(a.toNat+b.toNat) = UInt256.size+a.toNat := by omega
  rw [rearrange,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt ha]
  exact Nat.mod_eq_of_lt ha

theorem remainder_eval (env : SSA.Ref → UInt256) (size : Expr) (offset : Nat) :
    (remainder size offset).eval env = (Expr.binary 3 size (numeral offset)).eval env := by
  unfold remainder
  split
  · rename_i zero
    have zero : offset = 0 := by simpa using zero
    subst offset
    cases actual : size.eval env with
    | none => simp [Expr.eval,actual]
    | some n =>
      simp only [Expr.eval,actual,Word.binary,numeral]
      congr 1
      apply congrArg UInt256.mk
      apply Fin.ext
      change n.toNat = ((UInt256.size-0)+n.toNat)%UInt256.size
      simp only [Nat.sub_zero,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
      exact (Nat.mod_eq_of_lt n.val.isLt).symm
  · split
    · rename_i a k
      split
      · rename_i equal
        have equal : k.toNat = offset := by simpa using equal
        have literalEq : UInt256.ofNat offset = k := by
          rw [← equal]
          apply congrArg UInt256.mk
          apply Fin.ext
          exact Nat.mod_eq_of_lt k.val.isLt
        cases actual : a.eval env with
        | none => simp [Expr.eval,actual]
        | some x => simp [Expr.eval,numeral,actual,literalEq,Word.binary,word_add_sub]
      · exact Expr.eval_foldBinary env _ _ _
    · rename_i k a _
      split
      · rename_i equal
        have equal : k.toNat = offset := by simpa using equal
        have literalEq : UInt256.ofNat offset = k := by
          rw [← equal]
          apply congrArg UInt256.mk
          apply Fin.ext
          exact Nat.mod_eq_of_lt k.val.isLt
        have commute (x : UInt256) : UInt256.add k x = UInt256.add x k := by
          apply congrArg UInt256.mk
          apply Fin.ext
          change (k.toNat+x.toNat)%UInt256.size = (x.toNat+k.toNat)%UInt256.size
          rw [Nat.add_comm]
        cases actual : a.eval env with
        | none => simp [Expr.eval,actual]
        | some x => simp [Expr.eval,numeral,actual,literalEq,Word.binary,commute,word_add_sub]
      · exact Expr.eval_foldBinary env _ _ _
    · exact Expr.eval_foldBinary env _ _ _

theorem remainder_sound {env : SSA.Ref → UInt256} {size : Expr} {n : UInt256} {offset : Nat}
    (actual : size.eval env = some n) (small : offset < UInt256.size) (inside : offset ≤ n.toNat) :
    ∃ rest, (remainder size offset).eval env = some rest ∧ rest.toNat = n.toNat-offset := by
  refine ⟨UInt256.sub n (UInt256.ofNat offset),?_,?_⟩
  · rw [remainder_eval]
    simp [Expr.eval,Word.binary,numeral,actual]
  · change (n.val-(UInt256.ofNat offset).val).val = n.toNat-offset
    have size : (UInt256.ofNat offset).toNat = offset := numeral_nat _ small
    rw [Fin.sub_val_of_le (by change (UInt256.ofNat offset).toNat ≤ n.toNat; omega)]
    change n.toNat-(UInt256.ofNat offset).toNat = _
    rw [size]

private theorem covered_sequence (previous data written : Sequence) (query count destination offset : Nat)
    (linear : ∀ i, written.at i =
      if destination ≤ i ∧ i-destination < data.size then data.at (i-destination) else previous.at i)
    (distance : query = destination+offset) (covered : offset+count ≤ data.size) :
    (data.slice offset count).Equivalent (written.slice query count) := by
  constructor
  · rfl
  · intro i
    by_cases inside : i < count
    · rw [Sequence.slice_at inside,Sequence.slice_at inside,linear,ite_eq_left (by omega)]
      congr 1
      omega
    · simp [Sequence.slice,Sequence.at,inside]

private theorem suffix_sequence (previous data written : Sequence) (query count destination offset : Nat)
    (linear : ∀ i, written.at i =
      if destination ≤ i ∧ i-destination < data.size then data.at (i-destination) else previous.at i)
    (distance : destination = query+offset) (inside : offset ≤ count)
    (covered : count-offset ≤ data.size) :
    ((previous.slice query offset).concat (data.slice 0 (count-offset))).Equivalent
      (written.slice query count) := by
  constructor
  · simp only [Sequence.concat,Sequence.slice]
    omega
  · intro i
    by_cases valid : i < count
    · rw [Sequence.slice_at valid,linear,concat_at]
      change (if i < offset then (previous.slice query offset).at i
        else (data.slice 0 (count-offset)).at (i-offset)) = _
      by_cases leading : i < offset
      · rw [ite_eq_left leading,Sequence.slice_at leading,ite_eq_right (by omega)]
      · rw [ite_eq_right leading,Sequence.slice_at (by omega),ite_eq_left (by omega)]
        congr 1
        omega
    · have total : offset+(count-offset) = count := by omega
      simp [Sequence.at,Sequence.slice,Sequence.concat,total,valid]

private theorem prefix_sequence (previous data written : Sequence) (query count destination offset width : Nat)
    (linear : ∀ i, written.at i =
      if destination ≤ i ∧ i-destination < data.size then data.at (i-destination) else previous.at i)
    (distance : query = destination+offset) (widthEq : width = data.size-offset)
    (inside : offset ≤ data.size) (covered : width ≤ count) :
    ((data.slice offset width).concat (previous.slice (query+width) (count-width))).Equivalent
      (written.slice query count) := by
  constructor
  · simp only [Sequence.concat,Sequence.slice]
    omega
  · intro i
    by_cases valid : i < count
    · rw [Sequence.slice_at valid,linear,concat_at]
      change (if i < width then (data.slice offset width).at i
        else (previous.slice (query+width) (count-width)).at (i-width)) = _
      by_cases leading : i < width
      · rw [ite_eq_left leading,Sequence.slice_at leading,ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right leading,Sequence.slice_at (by omega),ite_eq_right (by omega)]
        congr 1
        omega
    · have total : width+(count-width) = count := by omega
      simp [Sequence.at,Sequence.slice,Sequence.concat,total,valid]

private theorem coveredUnder_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {data result : Value} {position length start size : Expr}
    {p m q n : UInt256} {old bytes written : Sequence}
    (known : ByteQuery.width data = some length) (dataEval : data.eval env = some bytes)
    (hp : position.eval env.words = some p) (hm : length.eval env.words = some m)
    (hq : start.eval env.words = some q) (hn : size.eval env.words = some n)
    (linear : ∀ i, written.at i =
      if p.toNat ≤ i ∧ i-p.toNat < bytes.size then bytes.at (i-p.toNat) else old.at i)
    (accepted : coveredUnder facts position length data start size = some result) :
    Same (result.eval env) (some (written.slice q.toNat n.toNat)) := by
  simp [coveredUnder,Option.bind_eq_some_iff,guard] at accepted
  obtain ⟨offset,distance,cover,rfl⟩ := accepted
  have location := distanceUnder_sound valid distance hp hq
  have covered := withinUnder_sound valid cover hn hm
  have width := ByteQuery.width_sound known dataEval hm
  have small : offset < UInt256.size := by
    have smallQuery : q.toNat < UInt256.size := q.val.isLt
    omega
  apply (slice_sound env data (numeral offset) size).trans
  simpa [Value.eval,dataEval,numeral,Expr.eval,hn,numeral_nat offset small] using
    Same.values (covered_sequence old bytes written q.toNat n.toNat p.toNat offset
      linear location (by omega))

private theorem suffixUnder_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {previous data result : Value} {position length start size : Expr}
    {p m q n : UInt256} {old bytes written : Sequence}
    (known : ByteQuery.width data = some length) (dataEval : data.eval env = some bytes)
    (oldEval : previous.eval env = some old)
    (hp : position.eval env.words = some p) (hm : length.eval env.words = some m)
    (hq : start.eval env.words = some q) (hn : size.eval env.words = some n)
    (linear : ∀ i, written.at i =
      if p.toNat ≤ i ∧ i-p.toNat < bytes.size then bytes.at (i-p.toNat) else old.at i)
    (accepted : suffixUnder facts previous position length data start size = some result) :
    Same (result.eval env) (some (written.slice q.toNat n.toNat)) := by
  simp [suffixUnder,Option.bind_eq_some_iff,guard] at accepted
  obtain ⟨offset,distance,⟨small,lower,cover⟩,rfl⟩ := accepted
  have location := distanceUnder_sound valid distance hq hp
  have sizeBound := boundsWith_sound env.words facts size valid hn
  have fits : offset ≤ n.toNat := Nat.le_trans lower sizeBound.1
  obtain ⟨rest,restEval,restNat⟩ := remainder_sound hn small fits
  have covered := withinUnder_sound valid cover restEval hm
  have width := ByteQuery.width_sound known dataEval hm
  have leading : Same ((Value.imageSlice previous start (numeral offset)).eval env)
      (some (old.slice q.toNat offset)) := by
    simpa [Value.eval,hq,oldEval,numeral,Expr.eval,numeral_nat offset small] using
      Same.refl (some (old.slice q.toNat offset))
  have trailing : Same ((slice data (numeral 0) (remainder size offset)).eval env)
      (some (bytes.slice 0 (n.toNat-offset))) := by
    apply (slice_sound env data (numeral 0) (remainder size offset)).trans
    simpa [Value.eval,dataEval,numeral,Expr.eval,restEval,restNat,
      show (UInt256.ofNat 0).toNat = 0 from rfl] using
      Same.refl (some (bytes.slice 0 (n.toNat-offset)))
  apply ((append_sound env (.imageSlice previous start (numeral offset))
    (slice data (numeral 0) (remainder size offset))).trans (leading.concat trailing)).trans
  exact Same.values (suffix_sequence old bytes written q.toNat n.toNat p.toNat offset
    linear location fits (by omega))

private theorem prefixUnder_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {previous data result : Value} {position length start size : Expr}
    {p m q n : UInt256} {old bytes written : Sequence}
    (known : ByteQuery.width data = some length) (dataEval : data.eval env = some bytes)
    (oldEval : previous.eval env = some old)
    (hp : position.eval env.words = some p) (hm : length.eval env.words = some m)
    (hq : start.eval env.words = some q) (hn : size.eval env.words = some n)
    (linear : ∀ i, written.at i =
      if p.toNat ≤ i ∧ i-p.toNat < bytes.size then bytes.at (i-p.toNat) else old.at i)
    (accepted : prefixUnder facts previous position length data start size = some result) :
    Same (result.eval env) (some (written.slice q.toNat n.toNat)) := by
  simp [prefixUnder,Option.bind_eq_some_iff,guard] at accepted
  obtain ⟨offset,distance,width,widthKnown,inside,lower,next,advanced,rfl⟩ := accepted
  have location := distanceUnder_sound valid distance hp hq
  obtain ⟨mv,mEval,mNat⟩ := constant_sound (env := env.words) widthKnown
  have same : mv = m := Option.some.inj (mEval.symm.trans hm)
  rw [same] at mNat
  have widthEq : bytes.size = width := (ByteQuery.width_sound known dataEval hm).trans mNat
  have sizeBound := boundsWith_sound env.words facts size valid hn
  have fits : width-offset ≤ n.toNat := Nat.le_trans (by omega) sizeBound.1
  have widthSmall : width < UInt256.size := by rw [← mNat]; exact m.val.isLt
  have offsetSmall : offset < UInt256.size := by omega
  have countSmall : width-offset < UInt256.size := by omega
  obtain ⟨after,afterEval,afterNat⟩ := advanceUnder_sound valid advanced hq
  obtain ⟨rest,restEval,restNat⟩ := remainder_sound hn countSmall fits
  have leading : Same ((slice data (numeral offset) (numeral (width-offset))).eval env)
      (some (bytes.slice offset (width-offset))) := by
    apply (slice_sound env data (numeral offset) (numeral (width-offset))).trans
    simpa [Value.eval,dataEval,numeral,Expr.eval,
      numeral_nat offset offsetSmall,numeral_nat (width-offset) countSmall] using
      Same.refl (some (bytes.slice offset (width-offset)))
  have trailing : Same ((Value.imageSlice previous next (remainder size (width-offset))).eval env)
      (some (old.slice (q.toNat+(width-offset)) (n.toNat-(width-offset)))) := by
    simpa [Value.eval,oldEval,afterEval,afterNat,restEval,restNat] using
      Same.refl (some (old.slice (q.toNat+(width-offset)) (n.toNat-(width-offset))))
  apply ((append_sound env (slice data (numeral offset) (numeral (width-offset)))
    (.imageSlice previous next (remainder size (width-offset)))).trans (leading.concat trailing)).trans
  exact Same.values (prefix_sequence old bytes written q.toNat n.toNat p.toNat offset (width-offset)
    linear location (by omega) (by omega) fits)

private theorem skippedUnder_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {previous data result : Value} {position length start size : Expr}
    {p m q n : UInt256} {old bytes written : Sequence}
    (known : ByteQuery.width data = some length) (dataEval : data.eval env = some bytes)
    (oldEval : previous.eval env = some old)
    (hp : position.eval env.words = some p) (hm : length.eval env.words = some m)
    (hq : start.eval env.words = some q) (hn : size.eval env.words = some n)
    (linear : ∀ i, written.at i =
      if p.toNat ≤ i ∧ i-p.toNat < bytes.size then bytes.at (i-p.toNat) else old.at i)
    (accepted : skippedUnder facts previous position length start size = some result) :
    Same (result.eval env) (some (written.slice q.toNat n.toNat)) := by
  have checked : disjointUnder facts position length start size = true ∧
      Value.imageSlice previous start size = result := by
    simpa [skippedUnder,Option.bind_eq_some_iff,guard] using accepted
  obtain ⟨apart,rfl⟩ := checked
  have separation := disjointUnder_sound valid apart hp hm hq hn
  have width := ByteQuery.width_sound known dataEval hm
  simp only [Value.eval,hq,hn,oldEval]
  apply Same.values
  constructor
  · rfl
  · intro i
    by_cases inside : i < n.toNat
    · rw [Sequence.slice_at inside,Sequence.slice_at inside,linear,ite_eq_right (by omega)]
    · simp [Sequence.slice,Sequence.at,inside]

theorem windowUnder_sound {env : Environment} {facts : List Fact}
    (valid : FactsHold env.words facts) {image : Value} {start size : Expr} {result : Value}
    (accepted : windowUnder facts image start size = some result) :
    Same (result.eval env) ((Value.imageSlice image start size).eval env) := by
  cases image with
  | imageWrite previous position words data =>
    simp [windowUnder,Option.bind_eq_some_iff,guard] at accepted
    obtain ⟨length,known,⟨oldTotal,dataTotal,positionTotal,startTotal,sizeTotal,lengthTotal,straight⟩,choice⟩ := accepted
    obtain ⟨old,oldEval⟩ := ByteQuery.total_sound env previous oldTotal
    obtain ⟨bytes,dataEval⟩ := ByteQuery.total_sound env data dataTotal
    obtain ⟨p,hp⟩ := ByteQuery.scalarTotal_sound env.words position positionTotal
    obtain ⟨q,hq⟩ := ByteQuery.scalarTotal_sound env.words start startTotal
    obtain ⟨n,hn⟩ := ByteQuery.scalarTotal_sound env.words size sizeTotal
    obtain ⟨m,hm⟩ := ByteQuery.scalarTotal_sound env.words length lengthTotal
    have allowed : words = false ∨ bytes.size%32 = 0 := by
      cases words with
      | false => exact Or.inl rfl
      | true =>
        right
        have parts : ByteQuery.wordSized data = true ∧
          (boundsWith facts position).hi+(boundsWith facts length).hi ≤ UInt256.size := by
          simpa [linearUnder] using straight
        exact ByteQuery.wordSized_sound data parts.1 dataEval
    have linear (i : Nat) : (old.imageWrite p.toNat words bytes).at i =
        if p.toNat ≤ i ∧ i-p.toNat < bytes.size then bytes.at (i-p.toNat) else old.at i :=
      linearUnder_at valid words old i straight hp hm dataEval known
    have actual : (Value.imageSlice (.imageWrite previous position words data) start size).eval env =
        some ((old.imageWrite p.toNat words bytes).slice q.toNat n.toNat) := by
      simp [Value.eval,hq,hn,oldEval,hp,dataEval,guard,allowed]
    rw [actual]
    rcases choice with skipped | ⟨_,whole | ⟨_,tail | ⟨_,head⟩⟩⟩
    · exact skippedUnder_sound valid known dataEval oldEval hp hm hq hn linear skipped
    · exact coveredUnder_sound valid known dataEval hp hm hq hn linear whole
    · exact suffixUnder_sound valid known dataEval oldEval hp hm hq hn linear tail
    · exact prefixUnder_sound valid known dataEval oldEval hp hm hq hn linear head
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords | concat | slice | select | imageSlice =>
    simp [windowUnder] at accepted

theorem queryUnder_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (image : Value) (start size : Expr) :
    Same ((queryUnder facts image start size).eval env) ((Value.imageSlice image start size).eval env) := by
  unfold queryUnder
  split
  · rename_i checked
    simp only [Bool.and_eq_true,beq_iff_eq] at checked
    obtain ⟨⟨rfl,total⟩,startTotal⟩ := checked
    obtain ⟨old,oldEval⟩ := ByteQuery.total_sound env image total
    obtain ⟨p,hp⟩ := ByteQuery.scalarTotal_sound env.words start startTotal
    simp only [Value.eval,hp,oldEval,numeral,Expr.eval]
    apply Same.values
    constructor
    · rfl
    · intro i
      simp [Sequence.zero,Sequence.slice,Sequence.at,show (UInt256.ofNat 0).toNat = 0 from rfl]
  · cases accepted : windowUnder facts image start size with
    | none => simpa only [accepted,Option.getD_none] using query_sound env image start size
    | some result => simpa only [accepted,Option.getD_some] using windowUnder_sound valid accepted

theorem passUnder_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (value : Value) :
    Same ((passUnder facts value).eval env) (value.eval env) := by
  induction value with
  | concat left right ih jh =>
    exact (append_sound env (passUnder facts left) (passUnder facts right)).trans (ih.concat jh)
  | slice value offset size ih =>
    exact (slice_sound env (passUnder facts value) offset size).trans (ih.slice _ _)
  | select condition yes no ih jh =>
    exact (choose_sound env condition (passUnder facts yes) (passUnder facts no)).trans (ih.choose jh _)
  | imageWrite previous start words data ih jh =>
    exact (write_sound env (passUnder facts previous) start words (passUnder facts data)).trans (ih.write jh _ _)
  | imageSlice image start size ih =>
    exact (queryUnder_sound env facts valid (passUnder facts image) start size).trans (ih.query _ _)
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords => exact Same.refl _

theorem normalizeUnderWithFuel_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (fuel : Nat) (value : Value) :
    Same ((normalizeUnderWithFuel facts fuel value).candidate.eval env) (value.eval env) :=
  Analysis.FixedPoint.iterate_related (passUnder facts) (fun a b => Same (a.eval env) (b.eval env))
    (fun _ => Same.refl _) (fun first second => first.trans second)
    (passUnder_sound env facts valid) fuel value

theorem normalizeUnderReport_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (value : Value) :
    Same ((normalizeUnderReport facts value).candidate.eval env) (value.eval env) :=
  normalizeUnderWithFuel_sound env facts valid (normalizationFuel value) value

theorem normalizeUnder_sound (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (value : Value) :
    Same ((normalizeUnder facts value).eval env) (value.eval env) :=
  Analysis.FixedPoint.accepted_related (passUnder facts) (fun a b => Same (a.eval env) (b.eval env))
    (fun _ => Same.refl _) (fun first second => first.trans second)
    (passUnder_sound env facts valid) (normalizationFuel value) value

theorem normalizeUnder_bytes (env : Environment) (facts : List Fact)
    (valid : FactsHold env.words facts) (value : Value) :
    ((normalizeUnder facts value).eval env).map Sequence.toBytes = (value.eval env).map Sequence.toBytes :=
  (normalizeUnder_sound env facts valid value).bytes

end Decompiler.MemoryBytes.ByteNormalize
