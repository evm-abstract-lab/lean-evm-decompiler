import Decompiler.High.Outline.Lines

/-!
A forward copy in complete words. The old loop reads the current
image on *each* iteration. Overlapping copies and an unaligned tail
cannot be replaced by one snapshot or a rounded byte count.

The extracted function takes an explicit byte argument and returns
the updated image together with both cursors and the remainder.
The guard, the load, the store and the back edge keep separate fees.
-/
namespace Decompiler.High.Outline.WordLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

structure Template where
  guard : List Nat
  load : List Nat
  store : List Nat
  advance : List Nat
  srcFirst : Bool
  dstFirst : Bool
  deriving BEq, Hashable

/-- The front meter stays at the call site. The copy itself is shared
    only when the body, including all internal fees, is identical. -/
structure Site where
  base : Nat
  args : List Expr
  template : Template

def names (i : Nat) : List (Option Nat) := [some i,some (i+1),some (i+2)]
def refs (i : Nat) : List Expr := [.var i,.var (i+1),.var (i+2)]
def image (i : Nat) (captured : Bool) : Expr := if captured then .var (i+7) else .buffer
def width : Expr := .literal (.uint 32)

def condition (i : Nat) := Expr.apply "<" [] [.var (i+2),width]

def load (i : Nat) (captured : Bool) : Expr :=
  .apply "unpack_bytes" [.uint 256]
    [.apply "slice_zero_padded" [] [image i captured,.var i,width]]

def store (i : Nat) (captured : Bool) : Expr :=
  .apply "overlay" [] [image i captured,.var (i+1),.apply "pack_bytes" [.uint 256] [.var (i+6)]]

/-- Keep operand order even for a commutative operation. A cursor
    or an immediate can have its own physical price and location. -/
def addends {α} (cursorFirst : Bool) (value size : α) : List α :=
  if cursorFirst then [value,size] else [size,value]

def advance (c : Template) (i : Nat) : List Expr :=
  [.apply "+" [] (addends c.srcFirst (.var i) width),
   .apply "+" [] (addends c.dstFirst (.var (i+1)) width),.apply "-" [] [.var (i+2),width]]

def update (i : Nat) : Expr :=
  .seq (.assign i (.var (i+3))) (.seq (.assign (i+1) (.var (i+4)))
    (.seq (.assign (i+2) (.var (i+5))) .nextIter))

def access (fs : List Nat) (i : Nat) := fs.map Fee.fixed ++ [.memory 3 (.var i) (.const 32) 0]

def commit (i : Nat) (captured : Bool) : Expr :=
  if captured then .assign (i+7) (store i true) else .setBuffer (store i false)

def write (c : Template) (i : Nat) (captured : Bool) : Expr :=
  .seq (.meter (access c.store (i+1)) (commit i captured))
    (.meter (c.advance.map Fee.fixed) (.tuple (advance c i)))

def copy (c : Template) (i : Nat) (captured : Bool) : Expr :=
  .bind false [some (i+6)] (.meter (access c.load i) (load i captured)) (write c i captured)

def results (i : Nat) (captured : Bool) : List Expr :=
  if captured then refs i ++ [.var (i+7)] else refs i

def choose (c : Template) (i : Nat) (captured : Bool) : Expr :=
  .branch (condition i) (.exitLoop (.tuple (results i captured))) (copy c i captured)

def body (c : Template) (i : Nat) (captured : Bool) : Expr :=
  .bind false (names (i+3)) (.meter (c.guard.map Fee.fixed) (choose c i captured)) (update i)

def outs (captured : Bool) : List Ty :=
  if captured then [.number,.number,.number,.bytes] else [.number,.number,.number]

def repeatCopy (c : Template) (i : Nat) (captured : Bool) : Expr := .loop (outs captured) (body c i captured)

def Site.source (p : Site) :=
  Expr.bind true (names p.base) (.tuple p.args) (repeatCopy p.template p.base false)

def returned (i : Nat) := names i ++ [some (i+7)]

def declaration (id : Nat) (c : Template) : Func :=
  ⟨id,[(0,.bytes),(1,.number),(2,.number),(3,.number)],outs true,
    .bind true (returned 4) (.tuple [.var 1,.var 2,.var 3,.var 0]) (repeatCopy c 4 true)⟩

def install (i : Nat) : Expr :=
  .seq (.setBuffer (.var (i+7))) (.tuple (refs i))

def Site.call (p : Site) (id : Nat) : Expr :=
  .bind false (returned p.base) (.invoke id (.buffer :: p.args)) (install p.base)

/-- Loop invariant at the transfer to the next guard. The callee
    has one extra mutable variable containing the current image. -/
structure Words where
  src : Scalar
  dst : Scalar
  size : Scalar

def Words.values (v : Words) := [v.src,v.dst,v.size]

def Words.locals (v : Words) (i : Nat) (tail : Locals) : Locals :=
  (i,v.src)::(i+1,v.dst)::(i+2,v.size)::tail

def Words.captured (v : Words) (m : ByteArray) (tail : Locals) : Locals :=
  v.locals 4 ((11,contents m)::tail)

def params (v : Words) (m : ByteArray) : Locals :=
  [(0,contents m),(1,v.src),(2,v.dst),(3,v.size)]

def frame (c : Template) (i : Nat) (captured : Bool) (ks : List Kont) : List Kont :=
  .bind (names (i+3)) (update i) :: .boundary (.repeatBody (body c i captured)) :: ks

private def fixed : List Fee → Option (List Nat)
  | [] => some []
  | .fixed n :: fs => return n :: (← fixed fs)
  | _ => none

/-- Recognition only proposes an extraction. Check the complete real
    expression before reserving any of its lexical positions. -/
def parse? : Expr → Option Site
  | e@(.bind true [some i,_,_] (.tuple args@(_::_::_::[]))
      (.loop _ (.bind false _ (.meter test (.branch _ _
        (.bind false _ (.meter read _) (.seq (.meter set _) (.meter step delta))))) _))) => do
    let .tuple [src,dst,_] := delta | none
    let first := fun e : Expr => e matches .apply "+" [] [.var _,.literal _]
    let c : Template := ⟨← fixed test,← fixed read.dropLast,← fixed set.dropLast,← fixed step,
      first src,first dst⟩
    let p : Site := ⟨i,args,c⟩
    guard (e == p.source)
    return p
  | _ => none

end Decompiler.High.Outline.WordLoop
