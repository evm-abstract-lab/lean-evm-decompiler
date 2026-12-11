import Decompiler.Reading.LayoutFacts

namespace Decompiler.Reading.MemoryOperands

open EvmSemantics MemoryBytes

/-- Address of an element behind a one-word header. The syntax records
    operand order so recognition can validate the original SSA expression. -/
structure IndexedAddress where
  base : Expr
  index : Expr
  baseFirst : Bool
  headerFirst : Bool
  scaleFirst : Bool
  outerHeader : Bool := false

def IndexedAddress.address (a : IndexedAddress) : Expr :=
  let width := numeral 32
  let scaled := if a.scaleFirst then Expr.binary 2 width a.index else Expr.binary 2 a.index width
  let offset := if a.headerFirst then Expr.binary 1 width scaled else Expr.binary 1 scaled width
  if a.outerHeader then
    let pair := if a.baseFirst then Expr.binary 1 a.base scaled else Expr.binary 1 scaled a.base
    if a.headerFirst then Expr.binary 1 width pair else Expr.binary 1 pair width
  else if a.baseFirst then Expr.binary 1 a.base offset else Expr.binary 1 offset a.base

private def stride? : Expr → Option (Expr × Bool)
  | .binary 2 l r =>
    if l == numeral 32 then some (r,true)
    else if r == numeral 32 then some (l,false) else none
  | _ => none

private def payload? (base : Expr) (baseFirst : Bool) : Expr → Option IndexedAddress
  | .binary 1 l r => do
    let headerFirst := l == numeral 32
    guard (headerFirst || r == numeral 32)
    let (index,scaleFirst) ← stride? (if headerFirst then r else l)
    return ⟨base,index,baseFirst,headerFirst,scaleFirst,false⟩
  | _ => none

private def outer? (header pair : Expr) (first : Bool) : Option IndexedAddress := do
  guard (header == numeral 32)
  let .binary 1 a b := pair | none
  (do let (i,s) ← stride? b; return ⟨a,i,true,first,s,true⟩) <|>
    (do let (i,s) ← stride? a; return ⟨b,i,false,first,s,true⟩)

def indexedAddress? (input : Expr) : Option { a : IndexedAddress // a.address = input } := do
  let .binary 1 l r := input | none
  let a ← payload? l true r <|> payload? r false l <|> outer? l r true <|> outer? r l false
  if h : a.address = input then some ⟨a,h⟩ else none

private theorem mul_comm (a b : UInt256) : UInt256.mul a b = UInt256.mul b a := by
  apply congrArg UInt256.mk
  apply Fin.ext
  change (a.toNat*b.toNat)%UInt256.size = (b.toNat*a.toNat)%UInt256.size
  rw [Nat.mul_comm]

/-- Element notation performs exactly the EVM word addition and multiplication.
    It supplies neither a bounds check nor a Solidity dynamic type. -/
theorem IndexedAddress.eval_address (a : IndexedAddress) (env : SSA.Ref → UInt256) :
    a.address.eval env = (do
      let base ← a.base.eval env
      let index ← a.index.eval env
      return UInt256.add base (UInt256.add (UInt256.ofNat 32) (UInt256.mul index (UInt256.ofNat 32)))) := by
  rcases a with ⟨base,index,baseFirst,headerFirst,scaleFirst,outerHeader⟩
  cases outerHeader <;> cases baseFirst <;> cases headerFirst <;> cases scaleFirst <;>
    cases hb : base.eval env <;> cases hi : index.eval env <;>
    simp [IndexedAddress.address,numeral,Expr.eval,Word.binary,hb,hi,
      WordLayout.add_comm,WordLayout.add_left_comm,mul_comm]

/-- A word-indexed view of the bytes of one immutable region version.
    The length clips that version. The EVM word multiplication determines
    the byte offset, including wrap, and a short slice is zero-padded. -/
structure RegionWord where
  region : RegionRef
  length : Expr
  index : Expr
  scaleFirst : Bool

def RegionWord.offset (word : RegionWord) : Expr :=
  if word.scaleFirst then .binary 2 (numeral 32) word.index
  else .binary 2 word.index (numeral 32)

def RegionWord.window (word : RegionWord) : ByteLift.Window :=
  ⟨.region word.region word.length, [], word.offset, numeral 32⟩

def RegionWord.evalBytes (word : RegionWord) (env : Environment) : Option Sequence := do
  let start ← word.offset.eval env.words
  let length ← word.length.eval env.words
  let contents := (Sequence.ofBytes (env.regionVersions word.region)).slice 0 length.toNat
  return contents.slice start.toNat 32

theorem RegionWord.eval_window (word : RegionWord) (env : Environment) :
    word.window.fallback env = word.evalBytes env := by
  simp [RegionWord.window,ByteLift.Window.fallback,ByteLift.Window.source,ByteLift.Window.image,
    Value.eval,RegionWord.evalBytes,numeral,Expr.eval]
  cases word.offset.eval env.words <;> cases word.length.eval env.words <;> rfl

/-- The final layout is authoritative for names, liveness and branch scope.
    An intervening overlay, even one at a different symbolic index, cannot
    be discarded by this presentation rule. -/
def regionWord? : (plan : LayoutFacts.Plan) →
    Option { word : RegionWord // ∀ env, plan.eval env = word.evalBytes env }
  | .fallback window => do
    let ⟨.region region length, [], .binary 2 a b, _⟩ := window | none
    let word : RegionWord := if b == numeral 32 then ⟨region,length,a,false⟩ else ⟨region,length,b,true⟩
    if h : word.window = window then
      return ⟨word, by intro env; show window.fallback env = _; rw [← h]; exact word.eval_window env⟩
    else none
  | _ => none

/-- Only complete ABI words may appear after the selector. Keep captures as
    byte values at their original binding instead of resampling a store RHS. -/
inductive Fields where
  | scalar (expr : Expr)
  | capture (site : Nat)
  | append (left right : Fields)

def Fields.bytes : Fields → Value
  | .scalar e => .word e
  | .capture pc => .saved pc (numeral 32)
  | .append l r => .concat l.bytes r.bytes

def fields? : (bytes : Value) → Option { fs : Fields // fs.bytes = bytes }
  | .word e => some ⟨.scalar e,rfl⟩
  | .saved pc size => if h : size = numeral 32 then some ⟨.capture pc,by simp [Fields.bytes,h]⟩ else none
  | .concat l r => do
    let ⟨a,ha⟩ ← fields? l
    let ⟨b,hb⟩ ← fields? r
    return ⟨.append a b,by simp [Fields.bytes,ha,hb]⟩
  | _ => none

inductive CallFrame where
  | selector (word : UInt256)
  | append (frame : CallFrame) (args : Fields)

def CallFrame.bytes : CallFrame → Value
  | .selector w => .slice (.word (.lit w)) (numeral 0) (numeral 4)
  | .append frame args => .concat frame.bytes args.bytes

def CallFrame.selectorBytes : CallFrame → ByteArray
  | .selector w => (IR.be32 w).extract 0 4
  | .append frame _ => frame.selectorBytes

/-- Recognize the actual concatenation tree. Dynamic tails, gaps, partially
    overwritten words and unrelated four-byte fragments do not match. -/
def callFrame? : (input : Value) → Option { frame : CallFrame // frame.bytes = input }
  | .slice (.word (.lit w)) start length =>
    if h : start = numeral 0 ∧ length = numeral 4 then
      some ⟨.selector w,by simp [CallFrame.bytes,h.1,h.2]⟩ else none
  | .concat l r => do
    let ⟨frame,left⟩ ← callFrame? l
    let ⟨args,right⟩ ← fields? r
    return ⟨.append frame args,by simp [CallFrame.bytes,left,right]⟩
  | _ => none

theorem callFrame_bytes_eval (env : Environment) {input : Value}
    (found : { frame : CallFrame // frame.bytes = input }) :
    found.val.bytes.eval env = input.eval env := congrArg (Value.eval env) found.property

end Decompiler.Reading.MemoryOperands
