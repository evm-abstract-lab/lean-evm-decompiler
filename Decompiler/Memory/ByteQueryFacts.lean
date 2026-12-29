import Decompiler.Memory.ByteImageResolveFacts
import Decompiler.Memory.ByteScatterFacts

namespace Decompiler.MemoryBytes.ByteQuery

open EvmSemantics

theorem scalarTotal_sound (env : SSA.Ref → UInt256) (e : Expr)
    (checked : scalarTotal e = true) : ∃ value, e.eval env = some value := by
  induction e with
  | ref r => exact ⟨env r,rfl⟩
  | lit n => exact ⟨n,rfl⟩
  | sampledHash pc | sampledUnary pc _ _ => exact ⟨env (.word pc),rfl⟩
  | unary op a ih =>
    simp only [scalarTotal,Bool.and_eq_true] at checked
    obtain ⟨x,hx⟩ := ih checked.2
    cases hop : Word.unary op with
    | none => simp [hop] at checked
    | some f => exact ⟨f x,by simp [Expr.eval,hop,hx]⟩
  | binary op a b ih jh =>
    simp only [scalarTotal,Bool.and_eq_true] at checked
    obtain ⟨x,hx⟩ := ih checked.1.2
    obtain ⟨y,hy⟩ := jh checked.2
    cases hop : Word.binary op with
    | none => simp [hop] at checked
    | some f => exact ⟨f x y,by simp [Expr.eval,hop,hx,hy]⟩
  | ternary op a b c ih jh kh =>
    simp only [scalarTotal,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at checked
    obtain ⟨x,hx⟩ := ih checked.1.1.2
    obtain ⟨y,hy⟩ := jh checked.1.2
    obtain ⟨z,hz⟩ := kh checked.2
    rcases checked.1.1.1 with rfl | rfl
    · exact ⟨UInt256.addMod x y z,by simp [Expr.eval,hx,hy,hz,Word.eval]⟩
    · exact ⟨UInt256.mulMod x y z,by simp [Expr.eval,hx,hy,hz,Word.eval]⟩

private theorem mul_multiple32 (a b : UInt256)
    (aligned : a.toNat%32 = 0 ∨ b.toNat%32 = 0) :
    (UInt256.mul a b).toNat%32 = 0 := by
  change (a.toNat*b.toNat%UInt256.size)%32 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ UInt256.size),Nat.mul_mod]
  rcases aligned with left | right
  · simp [left]
  · simp [right]

theorem multiple32_sound {env : SSA.Ref → UInt256} {e : Expr} {value : UInt256}
    (checked : multiple32 e = true) (evaluated : e.eval env = some value) :
    value.toNat%32 = 0 := by
  unfold multiple32 at checked
  split at checked
  · rename_i n
    have same : value = n := by simpa [Expr.eval] using evaluated.symm
    simpa [same] using checked
  · rename_i a n
    cases hx : a.eval env with
    | none => simp [Expr.eval,hx] at evaluated
    | some x =>
      have same : value = UInt256.mul x n := by simpa [Expr.eval,Word.binary,hx] using evaluated.symm
      rw [same]
      apply mul_multiple32
      right
      simpa using checked
  · rename_i n a _
    cases hx : a.eval env with
    | none => simp [Expr.eval,hx] at evaluated
    | some x =>
      have same : value = UInt256.mul n x := by simpa [Expr.eval,Word.binary,hx] using evaluated.symm
      rw [same]
      apply mul_multiple32
      left
      simpa using checked
  · contradiction

/-- A visible size is the actual denotational size, provided its operands
    evaluate. This theorem is shared by disjointness and full-coverage checks. -/
theorem width_sound {env : Environment} {value : Value} {size : Expr}
    {sequence : Sequence} {n : UInt256}
    (known : width value = some size) (computed : value.eval env = some sequence)
    (actual : size.eval env.words = some n) : sequence.size = n.toNat := by
  cases value with
  | empty =>
    have sizeEq : size = numeral 0 := by simpa [width] using known.symm
    have sequenceEq : sequence = Sequence.zero 0 := by simpa [Value.eval] using computed.symm
    have nEq : n = UInt256.ofNat 0 := by simpa [sizeEq,numeral,Expr.eval] using actual.symm
    rw [sequenceEq,nEq]
    rfl
  | word e =>
    have sizeEq : size = numeral 32 := by simpa [width] using known.symm
    have nEq : n = UInt256.ofNat 32 := by simpa [sizeEq,numeral,Expr.eval] using actual.symm
    cases he : e.eval env.words with
    | none => simp [Value.eval,he] at computed
    | some w =>
      have sequenceEq : sequence = Sequence.ofBytes (IR.be32 w) := by
        simpa [Value.eval,he] using computed.symm
      rw [sequenceEq,nEq]
      exact Proof.Memory.be32_size w
  | byte e =>
    have sizeEq : size = numeral 1 := by simpa [width] using known.symm
    have nEq : n = UInt256.ofNat 1 := by simpa [sizeEq,numeral,Expr.eval] using actual.symm
    cases he : e.eval env.words with
    | none => simp [Value.eval,he] at computed
    | some w =>
      have sequenceEq : sequence = Sequence.ofBytes ⟨#[UInt8.ofNat w.toNat]⟩ := by
        simpa [Value.eval,he] using computed.symm
      rw [sequenceEq,nEq]
      rfl
  | zero length =>
    have sizeEq : size = length := by simpa [width] using known.symm
    have sequenceEq : sequence = Sequence.zero n.toNat := by
      simpa [Value.eval,← sizeEq,actual] using computed.symm
    rw [sequenceEq]
    rfl
  | saved site length =>
    have sizeEq : size = length := by simpa [width] using known.symm
    have sequenceEq : sequence = (Sequence.ofBytes (env.saved site)).slice 0 n.toNat := by
      simpa [Value.eval,← sizeEq,actual] using computed.symm
    rw [sequenceEq]
    rfl
  | region reference length =>
    have sizeEq : size = length := by simpa [width] using known.symm
    have sequenceEq : sequence = (Sequence.ofBytes (env.regionVersions reference)).slice 0 n.toNat := by
      simpa [Value.eval,← sizeEq,actual] using computed.symm
    rw [sequenceEq]
    rfl
  | source kind site offset length =>
    have sizeEq : size = length := by simpa [width] using known.symm
    cases hp : offset.eval env.words with
    | none => simp [Value.eval,hp] at computed
    | some p =>
      simp [Value.eval,hp,← sizeEq,actual] at computed
      rw [← computed.2]
      rfl
  | slice previous offset length =>
    have sizeEq : size = length := by simpa [width] using known.symm
    cases old : previous.eval env with
    | none => simp [Value.eval,old] at computed
    | some original =>
      cases hp : offset.eval env.words with
      | none => simp [Value.eval,old,hp] at computed
      | some p =>
        have sequenceEq : sequence = original.slice p.toNat n.toNat := by
          simpa [Value.eval,old,hp,← sizeEq,actual] using computed.symm
        rw [sequenceEq]
        rfl
  | imageSlice previous offset length =>
    have sizeEq : size = length := by simpa [width] using known.symm
    cases hp : offset.eval env.words with
    | none => simp [Value.eval,hp] at computed
    | some p =>
      cases old : previous.eval env with
      | none => simp [Value.eval,old,hp,← sizeEq,actual] at computed
      | some original =>
        have sequenceEq : sequence = original.slice p.toNat n.toNat := by
          simpa [Value.eval,old,hp,← sizeEq,actual] using computed.symm
        rw [sequenceEq]
        rfl
  | returnedPrefix | storageWords | concat | select | imageWrite => simp [width] at known

theorem wordSized_sound {env : Environment} (value : Value) {sequence : Sequence}
    (checked : wordSized value = true) (evaluated : value.eval env = some sequence) :
    sequence.size%32 = 0 := by
  induction value generalizing sequence with
  | empty =>
    have same : sequence = Sequence.zero 0 := by simpa [Value.eval] using evaluated.symm
    rw [same]
    rfl
  | word e =>
    cases he : e.eval env.words with
    | none => simp [Value.eval,he] at evaluated
    | some w =>
      have same : sequence = Sequence.ofBytes (IR.be32 w) := by simpa [Value.eval,he] using evaluated.symm
      simp [same,Sequence.ofBytes]
  | byte | returnedPrefix | imageWrite => simp [wordSized] at checked
  | zero n | saved _ n | region _ n | source _ _ _ n | slice _ _ n | imageSlice _ _ n =>
    cases hn : n.eval env.words with
    | none => simp [Value.eval,hn] at evaluated
    | some size =>
      rw [width_sound rfl evaluated hn]
      exact multiple32_sound checked hn
  | storageWords site first count =>
    cases hp : first.eval env.words with
    | none => simp [Value.eval,hp] at evaluated
    | some p =>
      cases hn : count.eval env.words with
      | none => simp [Value.eval,hp,hn] at evaluated
      | some n =>
        have same : sequence = Sequence.storageWords (env.storage site) p n.toNat := by
          simpa [Value.eval,hp,hn] using evaluated.symm
        simp [same,Sequence.storageWords]
  | concat a b ih jh =>
    simp only [wordSized,Bool.and_eq_true] at checked
    cases ha : a.eval env with
    | none => simp [Value.eval,ha] at evaluated
    | some left =>
      cases hb : b.eval env with
      | none => simp [Value.eval,ha,hb] at evaluated
      | some right =>
        have same : sequence = left.concat right := by simpa [Value.eval,ha,hb] using evaluated.symm
        simp [same,Sequence.concat,Nat.add_mod,ih checked.1 ha,jh checked.2 hb]
  | select condition a b ih jh =>
    simp only [wordSized,Bool.and_eq_true] at checked
    cases hc : condition.eval env.words with
    | none => simp [Value.eval,hc] at evaluated
    | some c =>
      by_cases zero : c.toNat = 0
      · exact jh checked.2 (by simpa [Value.eval,hc,zero] using evaluated)
      · exact ih checked.1 (by simpa [Value.eval,hc,zero] using evaluated)

theorem total_sound (env : Environment) (value : Value) (checked : total value = true) :
    ∃ sequence, value.eval env = some sequence := by
  induction value with
  | empty => exact ⟨Sequence.zero 0,rfl⟩
  | word e | byte e | zero e | saved _ e | region _ e | returnedPrefix _ e =>
    obtain ⟨w,hw⟩ := scalarTotal_sound env.words e checked
    simp [Value.eval,hw]
  | source kind site p n =>
    simp only [total,Bool.and_eq_true,bne_iff_ne] at checked
    obtain ⟨position,hp⟩ := scalarTotal_sound env.words p checked.1.2
    obtain ⟨size,hn⟩ := scalarTotal_sound env.words n checked.2
    simp [Value.eval,hp,hn,checked.1.1]
  | storageWords site p n =>
    simp only [total,Bool.and_eq_true] at checked
    obtain ⟨position,hp⟩ := scalarTotal_sound env.words p checked.1
    obtain ⟨size,hn⟩ := scalarTotal_sound env.words n checked.2
    simp [Value.eval,hp,hn]
  | concat a b ih jh =>
    simp only [total,Bool.and_eq_true] at checked
    obtain ⟨left,ha⟩ := ih checked.1
    obtain ⟨right,hb⟩ := jh checked.2
    simp [Value.eval,ha,hb]
  | slice a p n ih | imageSlice a p n ih =>
    simp only [total,Bool.and_eq_true] at checked
    obtain ⟨old,ha⟩ := ih checked.1.1
    obtain ⟨position,hp⟩ := scalarTotal_sound env.words p checked.1.2
    obtain ⟨size,hn⟩ := scalarTotal_sound env.words n checked.2
    simp [Value.eval,ha,hp,hn]
  | select condition a b ih jh =>
    simp only [total,Bool.and_eq_true] at checked
    obtain ⟨c,hc⟩ := scalarTotal_sound env.words condition checked.1.1
    obtain ⟨left,ha⟩ := ih checked.1.2
    obtain ⟨right,hb⟩ := jh checked.2
    by_cases zero : c.toNat = 0 <;> simp [Value.eval,hc,ha,hb,zero]
  | imageWrite previous p words data ih jh =>
    simp only [total,Bool.and_eq_true] at checked
    obtain ⟨old,ha⟩ := ih checked.1.1.1
    obtain ⟨position,hp⟩ := scalarTotal_sound env.words p checked.1.1.2
    obtain ⟨bytes,hb⟩ := jh checked.1.2
    have aligned : !words || bytes.size%32 == 0 := by
      cases words with
      | false => rfl
      | true =>
        have shape : wordSized data = true := by simpa using checked.2
        simp [wordSized_sound data shape hb]
    have permitted : words = false ∨ bytes.size%32 = 0 := by simpa using aligned
    simp [Value.eval,ha,hp,hb,guard,permitted]

private theorem scatter_bound (modulus start length address index : Nat)
    (hit : wordScatterIndex modulus start length address = some index) :
    address < modulus+31 := by
  let phase := start%modulus%32
  let wordStart := phase+32*((address-phase)/32)
  by_cases low : phase ≤ address
  · by_cases high : wordStart < modulus
    · dsimp [wordStart] at high
      omega
    · have high' : ¬start%modulus%32+32*((address-start%modulus%32)/32) < modulus := high
      simp [wordScatterIndex,guard,high',failure] at hit
  · have low' : ¬start%modulus%32 ≤ address := low
    simp [wordScatterIndex,guard,low',failure] at hit

/-- Pointwise update semantics for both contiguous and wrapped-word placement.
    In particular, changing the unused extent of the previous image cannot
    change a query byte. -/
theorem imageWrite_at (previous data : Sequence) (start address : Nat) (words : Bool) :
    (previous.imageWrite start words data).at address =
      if words then
        match wordScatterIndex UInt256.size start data.size address with
        | some index => data.at index
        | none => previous.at address
      else if start ≤ address ∧ address-start < data.size then data.at (address-start)
        else previous.at address := by
  cases words with
  | false => exact Sequence.imageWrite_contiguous previous data start address
  | true =>
    by_cases inside : address < max previous.size (UInt256.size+31)
    · cases selected : wordScatterIndex UInt256.size start data.size address <;>
        simp [Sequence.imageWrite,Sequence.at,inside,selected]
    · have beyond : ¬address < previous.size := by omega
      have none : wordScatterIndex UInt256.size start data.size address = none := by
        cases h : wordScatterIndex UInt256.size start data.size address with
        | none => rfl
        | some index =>
          have upper := scatter_bound UInt256.size start data.size address index h
          omega
      simp [Sequence.imageWrite,Sequence.at,inside,beyond,none]

theorem scatter_linear (modulus start length address : Nat)
    (positive : 0 < modulus) (wordModulus : modulus%32 = 0)
    (wordLength : length%32 = 0)
    (fits : start+length ≤ modulus) :
    wordScatterIndex modulus start length address =
      if start ≤ address ∧ address-start < length then some (address-start) else none := by
  let count := length/32
  have sized : length = 32*count := by dsimp [count]; omega
  have single : 32*count ≤ modulus := by omega
  by_cases hits : start ≤ address ∧ address-start < length
  · rw [ite_eq_left hits,sized]
    let k := (address-start)/32
    let byte := (address-start)%32
    have ik : k < count := by dsimp [k,count]; omega
    have ib : byte < 32 := Nat.mod_lt _ (by decide)
    have addressEq : start+32*k+byte = address := by dsimp [k,byte]; omega
    have offsetEq : 32*k+byte = address-start := by dsimp [k,byte]; omega
    have noWrap : start+32*k < modulus := by omega
    have selected := wordScatterIndex_at_word modulus start count k byte
      positive wordModulus single ik ib
    rw [Nat.mod_eq_of_lt noWrap,addressEq,offsetEq] at selected
    exact selected
  · rw [ite_eq_right hits]
    cases h : wordScatterIndex modulus start length address with
    | none => rfl
    | some index =>
      have h' : wordScatterIndex modulus start (32*count) address = some index := by
        simpa only [← sized] using h
      obtain ⟨k,byte,ik,ib,position,_⟩ := wordScatterIndex_some modulus start count address index
        positive wordModulus single h'
      have noWrap : start+32*k < modulus := by omega
      rw [Nat.mod_eq_of_lt noWrap] at position
      omega

theorem linear_at {env : Environment} {start size : Expr} {p n : UInt256}
    {value : Value} {data : Sequence} (words : Bool) (previous : Sequence) (address : Nat)
    (checked : linear start size words value = true)
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (evaluated : value.eval env = some data) (known : width value = some size) :
    (previous.imageWrite p.toNat words data).at address =
      if p.toNat ≤ address ∧ address-p.toNat < data.size then data.at (address-p.toNat)
        else previous.at address := by
  cases words with
  | false => exact Sequence.imageWrite_contiguous previous data p.toNat address
  | true =>
    simp only [linear,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at checked
    have sizeEq := width_sound known evaluated hn
    have length := wordSized_sound value checked.1 evaluated
    have bp := bounds_sound env.words start hp
    have bn := bounds_sound env.words size hn
    change (bounds start).lo ≤ p.toNat ∧ p.toNat ≤ (bounds start).hi at bp
    change (bounds size).lo ≤ n.toNat ∧ n.toNat ≤ (bounds size).hi at bn
    have fits : p.toNat+data.size ≤ UInt256.size := by omega
    rw [imageWrite_at]
    change (match wordScatterIndex UInt256.size p.toNat data.size address with
      | some index => data.at index | none => previous.at address) = _
    rw [scatter_linear UInt256.size p.toNat data.size address (by decide) (by decide)
      length fits]
    by_cases hit : p.toNat ≤ address ∧ address-p.toNat < data.size <;> simp [hit]

theorem covers_sound {env : SSA.Ref → UInt256} {start size query count : Expr}
    {p n q m : UInt256} (checked : covers start size query count = true)
    (hp : start.eval env = some p) (hn : size.eval env = some n)
    (hq : query.eval env = some q) (hm : count.eval env = some m) :
    p.toNat ≤ q.toNat ∧ q.toNat+m.toNat ≤ p.toNat+n.toNat := by
  cases offset : distance start query with
  | none => simp [covers,offset] at checked
  | some k =>
    have contained : within k count size = true := by simpa [covers,offset] using checked
    have position := distance_sound offset hp hq
    have cover := within_sound contained hm hn
    omega

/-- Equality of successful query bytes together with preservation of failure.
    Full image extents and bytes outside the query may differ after pruning. -/
inductive Agreement (start size : Nat) : Option Sequence → Option Sequence → Prop
  | failed : Agreement start size none none
  | values {left right : Sequence}
      (bytes : ∀ i, i < size → left.at (start+i) = right.at (start+i)) :
      Agreement start size (some left) (some right)

theorem Agreement.refl (start size : Nat) (result : Option Sequence) :
    Agreement start size result result := by
  cases result with
  | none => exact .failed
  | some value => exact .values (fun _ _ => rfl)

theorem Agreement.trans {start size : Nat} {a b c : Option Sequence}
    (ab : Agreement start size a b) (bc : Agreement start size b c) :
    Agreement start size a c := by
  cases ab with
  | failed => cases bc; exact .failed
  | values first =>
    cases bc with
    | values second => exact .values (fun i inside => (first i inside).trans (second i inside))

theorem Agreement.success {start size : Nat} {left : Sequence} {result : Option Sequence}
    (same : Agreement start size (some left) result) :
    ∃ right, result = some right ∧
      ∀ i, i < size → left.at (start+i) = right.at (start+i) := by
  cases same with
  | values bytes => exact ⟨_,rfl,bytes⟩

private theorem Agreement.update {start size : Nat} {left right : Option Sequence}
    (same : Agreement start size left right) (position : Option UInt256)
    (data : Option Sequence) (words : Bool) :
    Agreement start size
      (do let old ← left; let p ← position; let bytes ← data
          guard (!words || bytes.size%32 == 0)
          return old.imageWrite p.toNat words bytes)
      (do let old ← right; let p ← position; let bytes ← data
          guard (!words || bytes.size%32 == 0)
          return old.imageWrite p.toNat words bytes) := by
  cases same with
  | failed => exact .failed
  | values oldBytes =>
    cases position with
    | none => exact .failed
    | some p =>
      cases data with
      | none => exact .failed
      | some bytes =>
        by_cases allowed : words = false ∨ bytes.size%32 = 0
        · simp only [Option.bind_some,guard,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
            allowed,↓reduceIte,pure,Option.bind_eq_bind]
          apply Agreement.values
          intro i inside
          rw [imageWrite_at,imageWrite_at,oldBytes i inside]
        · simpa [guard,allowed,failure] using (Agreement.failed (start := start) (size := size))

private theorem Agreement.write {env : Environment} {start size : Nat} {previous next : Value}
    (same : Agreement start size (previous.eval env) (next.eval env))
    (position : Expr) (words : Bool) (data : Value) :
    Agreement start size ((Value.imageWrite previous position words data).eval env)
      ((Value.imageWrite next position words data).eval env) :=
  same.update (position.eval env.words) (data.eval env) words

private theorem linear_permitted {env : Environment} {start size : Expr} {value : Value}
    {data : Sequence} {words : Bool} (checked : linear start size words value = true)
    (evaluated : value.eval env = some data) : words = false ∨ data.size%32 = 0 := by
  cases words with
  | false => exact Or.inl rfl
  | true =>
    have parts : wordSized value = true ∧
        (bounds start).hi+(bounds size).hi ≤ UInt256.size := by simpa [linear] using checked
    exact Or.inr (wordSized_sound value parts.1 evaluated)

/-- Removing a disjoint latest write preserves failures as well as bytes.
    Address/data totality is what makes discarding those strict operands legal. -/
theorem skip_write {env : Environment} {previous data : Value}
    {position widthExpr start size : Expr} {p n : UInt256} {words : Bool}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (known : width data = some widthExpr) (lengthTotal : scalarTotal widthExpr = true)
    (locationTotal : scalarTotal position = true) (dataTotal : total data = true)
    (straight : linear position widthExpr words data = true)
    (apart : disjoint position widthExpr start size = true) :
    Agreement p.toNat n.toNat ((Value.imageWrite previous position words data).eval env)
      (previous.eval env) := by
  obtain ⟨location,hl⟩ := scalarTotal_sound env.words position locationTotal
  obtain ⟨length,hw⟩ := scalarTotal_sound env.words widthExpr lengthTotal
  obtain ⟨bytes,hb⟩ := total_sound env data dataTotal
  have permitted := linear_permitted straight hb
  cases old : previous.eval env with
  | none => simpa [Value.eval,old] using (Agreement.failed (start := p.toNat) (size := n.toNat))
  | some original =>
    simp [Value.eval,old,hl,hb,guard,permitted]
    apply Agreement.values
    intro i inside
    rw [linear_at words original (p.toNat+i) straight hl hw hb known]
    have sizeEq := width_sound known hb hw
    have separate := disjoint_sound apart hl hw hp hn
    rw [ite_eq_right (by omega)]

/-- Once this write covers the query, older history is byte-dead in that
    window. It is replaced by zero only if its evaluation cannot fail. -/
theorem cover_write {env : Environment} {previous data : Value}
    {position widthExpr start size : Expr} {p n : UInt256} {words : Bool}
    (hp : start.eval env.words = some p) (hn : size.eval env.words = some n)
    (known : width data = some widthExpr) (lengthTotal : scalarTotal widthExpr = true)
    (oldTotal : total previous = true)
    (straight : linear position widthExpr words data = true)
    (cover : covers position widthExpr start size = true) :
    Agreement p.toNat n.toNat ((Value.imageWrite previous position words data).eval env)
      ((Value.imageWrite .empty position words data).eval env) := by
  obtain ⟨original,old⟩ := total_sound env previous oldTotal
  obtain ⟨length,hw⟩ := scalarTotal_sound env.words widthExpr lengthTotal
  cases hl : position.eval env.words with
  | none => simpa [Value.eval,old,hl] using (Agreement.failed (start := p.toNat) (size := n.toNat))
  | some location =>
    cases hb : data.eval env with
    | none => simpa [Value.eval,old,hl,hb] using (Agreement.failed (start := p.toNat) (size := n.toNat))
    | some bytes =>
      have permitted := linear_permitted straight hb
      simp [Value.eval,old,hl,hb,guard,permitted]
      apply Agreement.values
      intro i inside
      rw [linear_at words original (p.toNat+i) straight hl hw hb known,
        linear_at words (Sequence.zero 0) (p.toNat+i) straight hl hw hb known]
      have sizeEq := width_sound known hb hw
      have contained := covers_sound cover hl hw hp hn
      simp only [ite_eq_left (show location.toNat ≤ p.toNat+i ∧
        p.toNat+i-location.toNat < bytes.size from by omega)]

/-- The actual pruning algorithm preserves failed evaluation and every byte
    in the requested window. There are no reachability, length/gas, or contract
    assumptions: interval checks are justified by the existing scalar proofs. -/
theorem prune_sound (env : Environment) (image : Value) (start size : Expr)
    {p n : UInt256} (hp : start.eval env.words = some p) (hn : size.eval env.words = some n) :
    Agreement p.toNat n.toNat (image.eval env) ((prune image start size).eval env) := by
  induction image with
  | imageWrite previous position words data ih _ =>
    have kept := ih.write position words data
    simp only [prune]
    cases known : width data with
    | none => simpa only [known] using kept
    | some length =>
      by_cases checked : scalarTotal length = true ∧ linear position length words data = true
      · simp only [Bool.and_eq_true,checked]
        by_cases skip : (scalarTotal position = true ∧ total data = true) ∧
            disjoint position length start size = true
        · have drop := skip_write (previous := previous) hp hn known checked.1
            skip.1.1 skip.1.2 checked.2 skip.2
          simpa [skip] using drop.trans ih
        · by_cases truncate : total previous = true ∧ covers position length start size = true
          · have cut := cover_write hp hn known checked.1 truncate.1 checked.2 truncate.2
            simpa [skip,truncate] using cut
          · simpa [skip,truncate] using kept
      · simpa [checked] using kept
  | select condition yes no ih jh =>
    cases hc : condition.eval env.words with
    | none => simpa [prune,Value.eval,hc] using (Agreement.failed (start := p.toNat) (size := n.toNat))
    | some c =>
      by_cases zero : c.toNat = 0
      · simpa [prune,Value.eval,hc,zero] using jh
      · simpa [prune,Value.eval,hc,zero] using ih
  | empty | word | byte | zero | source | saved | region | returnedPrefix | storageWords | concat | slice | imageSlice =>
    exact Agreement.refl _ _ _

/-- Concrete byte equality of the query includes `none = none`: pruning never
    turns a failing strict producer into a successful byte result. -/
theorem prune_query (env : Environment) (image : Value) (start size : Expr) :
    ((Value.imageSlice (prune image start size) start size).eval env).map Sequence.toBytes =
      ((Value.imageSlice image start size).eval env).map Sequence.toBytes := by
  cases hp : start.eval env.words with
  | none => simp [Value.eval,hp]
  | some p =>
    cases hn : size.eval env.words with
    | none => simp [Value.eval,hp,hn]
    | some n =>
      have same := prune_sound env image start size hp hn
      have sliced {left right : Option Sequence} (agree : Agreement p.toNat n.toNat left right) :
          (left.map (fun s => (s.slice p.toNat n.toNat).toBytes)) =
            (right.map (fun s => (s.slice p.toNat n.toNat).toBytes)) := by
        cases agree with
        | failed => rfl
        | values bytes =>
          simp only [Option.map_some]
          congr 1
          apply Proof.Memory.bytes_ext (by simp [Sequence.slice])
          intro i inside
          have hi : i < n.toNat := by simpa [Sequence.slice] using inside
          rw [Sequence.toBytes_at,Sequence.toBytes_at,Sequence.slice_at hi,Sequence.slice_at hi]
          exact bytes i hi
      simpa [Value.eval,hp,hn,Option.map_eq_bind,Function.comp_def,Option.bind_assoc] using (sliced same).symm

end Decompiler.MemoryBytes.ByteQuery

namespace Decompiler.MemoryBytes.ByteImage

open EvmSemantics

/-- Correctness of the actual pruned resolver. The original complete-image
    invariant suffices; the pruned history is required to match only the queried
    bytes, and is never installed as the persistent complete image. -/
theorem resolvePruned_sound {image : Image} {env : Environment} {memory : ByteArray}
    {start size : Expr} {p n : UInt256} {value : Value}
    (holds : image.Holds env memory) (hp : start.eval env.words = some p)
    (hn : size.eval env.words = some n) (hit : resolvePruned image start size = some value) :
    value.Resolves env memory p.toNat n.toNat := by
  obtain ⟨original,evaluated,contents⟩ := holds
  have agree := ByteQuery.prune_sound env image.value start size hp hn
  rw [evaluated] at agree
  obtain ⟨pruned,computed,bytes⟩ := agree.success
  have localImage : (Image.mk (ByteQuery.prune image.value start size)).Holds env pruned.toBytes := by
    refine ⟨pruned,computed,?_⟩
    intro address
    exact (Sequence.toBytes_at pruned address).symm
  have resolved := resolve_sound localImage hp hn hit
  obtain ⟨sequence,valueEval,sizeEq,known⟩ := resolved
  refine ⟨sequence,valueEval,sizeEq,?_⟩
  intro i inside
  have hi : i < n.toNat := by omega
  calc memory[p.toNat+i]?.getD 0 = original.at (p.toNat+i) := (contents _).symm
       _ = pruned.at (p.toNat+i) := bytes i hi
       _ = pruned.toBytes[p.toNat+i]?.getD 0 := (Sequence.toBytes_at pruned _).symm
       _ = sequence.at i := known i inside

end Decompiler.MemoryBytes.ByteImage
