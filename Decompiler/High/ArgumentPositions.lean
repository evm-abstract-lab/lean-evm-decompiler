import Decompiler.High.Positions

/-!
A removed scalar can be used in several shared functions. Each definition
precedes all callers in the text, so a textual minimum over its parameter
references can pick a different invocation. Put each free scalar back at
its actual argument before resolving the uses of removed bindings.
Operations, prices and helper-local variables keep their own spans.
-/
namespace Decompiler.High.Positions
open EvmLang.High

structure Helper where
  root : SpanIndex
  fn : Func

private abbrev Inputs := List (Nat × SpanIndex)

private def underPrices (go : SpanIndex → SpanIndex) : SpanIndex → SpanIndex
  | .price f r first past rest => .price f r first past (underPrices go rest)
  | pos => go pos

private def operand : SpanIndex → SpanIndex
  | .price _ _ _ _ next => operand next
  | p => p

private def freeWords (args : Inputs) (pos : SpanIndex) : EvmLang.High.Expr → SpanIndex
  | .var i => (args.lookup i).getD pos
  | .meter [] e => group pos [freeWords args (pos.child 0) e]
  | .meter _ e => underPrices (fun p => freeWords args p e) pos
  | .bind _ ns e u =>
    let kept := args.filter fun p => !ns.contains (some p.1)
    group pos [freeWords args (pos.child 0) e,freeWords kept (pos.child 1) u]
  | .seq a b | .orElse a b | .andThen a b | .whileDo a b =>
    group pos [freeWords args (pos.child 0) a,freeWords args (pos.child 1) b]
  | .branch c a b =>
    group pos [freeWords args (pos.child 0) c,freeWords args (pos.child 1) a,
      freeWords args (pos.child 2) b]
  | .apply op _ es => group pos (children (op == "abi.packed_store") 0 es)
  | .tuple es | .invoke _ es => group pos (children false 0 es)
  | .assign _ a | .loop _ a | .exitLoop a => group pos [freeWords args (pos.child 0) a]
  | _ => pos
where
  children (packed : Bool) (i : Nat) : List EvmLang.High.Expr → List SpanIndex
    | [] => []
    | e::es =>
      let here := pos.child i
      let actual := freeWords args here e
      -- The first argument is the old image, followed by offset/value
      -- pairs. Two separate stores may take the very same argument.
      let site := if packed && i > 0 && i % 2 == 0 then
          match e,firstSpan here with
          | .var n,some (f,r) =>
            if (args.lookup n).isSome then .field f r actual else actual
          | _,_ => actual
        else actual
      site :: children packed (i+1) es

def Helper.atCall (defn : Helper) (call : SpanIndex) : SpanIndex := Id.run do
  let .node _ _ xs := call | return defn.root
  let mut actual := []
  for (n,ty) in defn.fn.params, arg in xs do
    if ty == .number || ty == .boolean then
      let p := operand arg
      if let some (f,r) := firstSpan p then
        if f.first < f.past && r.first < r.past then actual := (n,p)::actual
  if actual.isEmpty then return defn.root
  return freeWords actual defn.root defn.fn.body

end Decompiler.High.Positions
