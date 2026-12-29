import Decompiler.High.Outline.Lines

/-! One mutable word in the caller, one word and an explicit byte
image in the shared function. The immutable body can have arbitrarily
many private names. Both updates consume the old values first. -/
namespace Decompiler.High.Outline.IndexLoop
open EvmLang EvmLang.High EvmSemantics EVM DecompilerBase.Structured Simplify Flow

def update (i : Nat) := Expr.seq (.assign i (.var (i+1))) .nextIter

/-- Compute the step while the old index is available. The last image
    is already in a distinct private slot before either assignment. -/
def change (k image : Nat) (next : Expr) :=
  Expr.seq (.assign k next) (.assign (k+1) (.var image))

def old (i : Nat) (e : Expr) := Expr.bind false [some (i+1)] e (update i)

def localWord (i : Nat) (v : Scalar) (x : Locals) : Locals := (i,v)::x
def locals (k : Nat) (v : Scalar) (m : ByteArray) (env : Locals) : Locals :=
  (k+1,contents m)::(k,v)::env

def oldFrame (i : Nat) (e : Expr) (a : List Kont) : List Kont :=
  .bind [some (i+1)] (update i):: .boundary (.repeatBody (old i e)) :: a

def stop (i : Nat) := Expr.exitLoop (.var i)
def outputs (withIndex : Bool) : List Ty :=
  if withIndex then [.number,.bytes] else [.bytes]

def returned (withIndex : Bool) (w : Scalar) (m : ByteArray) :=
  if withIndex then [w,contents m] else [contents m]

def finish (k : Nat) (withIndex : Bool) : Expr :=
  if withIndex then .tuple [.var k,.var (k+1)] else .var (k+1)

def quit := Expr.exitLoop (.literal .unit)
def iteration (condition body : Expr) := Expr.branch condition body quit

def afterLoop (k : Nat) (withIndex : Bool) (b : List Kont) : List Kont :=
  .next (finish k withIndex) :: .pop 2 :: b

def first (i : Nat) (seed : UInt256) (e : Expr) :=
  Expr.bind true [some i] (.literal (.uint seed)) (.loop [.number] (old i e))

def second (k : Nat) (seed : UInt256) (condition body : Expr) (withIndex : Bool) :=
  Expr.bind true [some (k+1),some k] (.tuple [.var 0,.literal (.uint seed)])
    (.seq (.whileDo condition body) (finish k withIndex))

end Decompiler.High.Outline.IndexLoop
