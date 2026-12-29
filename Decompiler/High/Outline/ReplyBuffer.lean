import Decompiler.High.Outline.Results

/-!
A helper receives the original size sample, private byte image and
complete return data. Only the caller commits the resulting bytes.
The repeated samples inside the nonempty arm retain their own fees.
-/
namespace Decompiler.High.Outline.ReplyBuffer
open EvmLang EvmLang.High EvmSemantics EVM Simplify Flow

structure Costs where
  test : List Nat
  empty : List Nat
  cursor : List Nat
  first : List Nat
  allocate : List Nat
  header : List Nat
  offset : List Nat
  finish : List Nat
  absent : UInt256
  deriving Inhabited, BEq, Hashable

structure Site where
  localId : Nat
  prefixFees : List Fee
  costs : Costs

abbrev num (v : UInt256) : EvmLang.High.Expr := .literal (.uint v)
abbrev fixed (ns : List Nat) := ns.map Fee.fixed
abbrev width := EvmLang.Field.uint 256
abbrev lengthRead := EvmLang.High.Expr.apply "evm.returndatasize" [] []
abbrev dataRead := EvmLang.High.Expr.apply "evm.returndata" [] []
abbrev cursorFee := Fee.memory 3 (.const 64) (.const 32) 0
abbrev storeFee (n : Nat) := Fee.memory 3 (.var n) (.const 32) 0
abbrev copyFee (n k : Nat) := Fee.returnRange 3 (.var n) (.const 0) (.var k) 3
abbrev check (n : Nat) := EvmLang.High.Expr.apply "==" [] [.var n,num 0]
abbrev nextWord (n : Nat) := EvmLang.High.Expr.apply "+" [] [.var n,num 32]
abbrev pointer (image : EvmLang.High.Expr) := EvmLang.High.Expr.apply "unpack_bytes" [width]
  [.apply "slice_zero_padded" [] [image,num 64,num 32]]
abbrev write (image addr data : EvmLang.High.Expr) :=
  EvmLang.High.Expr.apply "overlay" [] [image,addr,data]
abbrev pack (e : EvmLang.High.Expr) := EvmLang.High.Expr.apply "pack_bytes" [width] [e]
abbrev allocate (image : EvmLang.High.Expr) (p len : Nat) :=
  write image (num 64) (pack (.apply "+" [] [.var p,.apply "abi.dynamic_size" [] [.var len]]))
abbrev header (image : EvmLang.High.Expr) (p len : Nat) := write image (.var p) (pack (.var len))
abbrev slice (data : EvmLang.High.Expr) (k : Nat) := EvmLang.High.Expr.apply "slice" [] [data,num 0,.var k]
abbrev copy (image data : EvmLang.High.Expr) (p len : Nat) := write image (.var p) (slice data len)
abbrev localBind (i : Nat) (e t : EvmLang.High.Expr) := EvmLang.High.Expr.bind false [some i] e t
abbrev commit (fees : List Fee) (e t : EvmLang.High.Expr) :=
  EvmLang.High.Expr.seq (.meter fees (.setBuffer e)) t

def payload (n : Nat) (c : Costs) :=
  localBind (n+3) (.meter (fixed c.cursor ++ [cursorFee]) (pointer .buffer)) <|
  localBind (n+4) (.meter (fixed c.first) lengthRead) <|
  commit (fixed c.allocate ++ [cursorFee]) (allocate .buffer (n+3) (n+4)) <|
  localBind (n+8) lengthRead <|
  commit (fixed c.header ++ [storeFee (n+3)]) (header .buffer (n+3) (n+8)) <|
  localBind (n+9) lengthRead <|
  localBind (n+10) (.meter (fixed c.offset) (nextWord (n+3))) <|
  commit [copyFee (n+10) (n+9)] (copy .buffer dataRead (n+10) (n+9)) <|
  .meter (fixed c.finish) (.tuple [.var n,.var (n+3)])

def sourceChoice (n : Nat) (c : Costs) :=
  EvmLang.High.Expr.meter (fixed c.test) (.branch (check n)
    (.meter (fixed c.empty) (.tuple [.var n,num c.absent])) (payload n c))

def oldNames (n : Nat) := [some (n+1),some (n+2)]
def newNames (n : Nat) := oldNames n ++ [some n]

def Site.source (p : Site) (u : EvmLang.High.Expr) :=
  localBind p.localId (.meter p.prefixFees lengthRead)
    (.bind false (oldNames p.localId) (sourceChoice p.localId p.costs) u)

/-- Keep every original size checkpoint, but use the first sample
    directly in allocation, header storage and the strict copy. The
    innermost meter still owns the operation's original prices. -/
def build (c : Costs) :=
  localBind 3 (.meter (fixed c.cursor ++ [cursorFee]) (pointer (.var 1))) <|
  localBind 5 (.meter (fixed c.first ++ [.fixed 2]) <|
    .meter (fixed c.allocate ++ [cursorFee]) (allocate (.var 1) 3 0)) <|
  localBind 7 (.meter [.fixed 2] <|
    .meter (fixed c.header ++ [storeFee 3]) (header (.var 5) 3 0)) <|
  localBind 9 (.meter [.fixed 2] (.meter (fixed c.offset) (nextWord 3))) <|
  localBind 10 (.meter [copyFee 9 0] (copy (.var 7) (.var 2) 9 0)) <|
  .meter (fixed c.finish) (.tuple [.var 0,.var 3,.var 10])

def body (c : Costs) := EvmLang.High.Expr.meter (fixed c.test) (.branch (check 0)
  (.meter (fixed c.empty) (.tuple [.var 0,num c.absent,.var 1])) (build c))

def declaration (id : Nat) (c : Costs) : Func :=
  ⟨id,[(0,.number),(1,.bytes),(2,.bytes)],[.number,.number,.bytes],body c⟩

def Site.call (p : Site) (id : Nat) (v : EvmLang.High.Expr) :=
  EvmLang.High.Expr.bind false (newNames p.localId)
    (.invoke id [.meter p.prefixFees lengthRead,.buffer,dataRead])
    (.seq (.setBuffer (.var p.localId)) v)

def params (n : UInt256) (buf data : ByteArray) : Locals :=
  [(0,.uint n),(1,contents buf),(2,contents data)]

def afterCall (n : Nat) (v : EvmLang.High.Expr) : Kont :=
  .bind (newNames n) (.seq (.setBuffer (.var n)) v)

def Site.next (p : Site) (q : Scope) :=
  let n := p.localId
  ScopeAfter q [n+1,n+2,n] [n+1,n+2]

end Decompiler.High.Outline.ReplyBuffer
