import Decompiler.High.Images.Preserve
import DecompilerBase.Formal.Contract

/-!
The function table has already been selected. An unpriced installation
between two calls can become an explicit bytes argument when the consumer
immediately replaces the image again. Neither call nor any fee is removed.
-/
namespace Decompiler.High.Images
open EvmLang EvmLang.High DecompilerBase.Structured

inductive Trace where
  | same
  | pair (left right : Trace)
  | branch (test yes no : Trace)
  | unary (body : Trace)
  | meter (count : Nat) (body : Trace)
  | handoff (tuple : Bool) (prices : Nat) (rest : Trace)
  | overlay (prices : Nat) (rest : Trace)
  | series (first second : Trace)

def Trace.changed : Trace → Bool
  | .same => false
  | _ => true

private structure Match (d : Document) (e : Expr) where
  site : Site d
  tail : Expr
  exactSite : site.source tail = e

private def resultSlot (ns : List (Option Nat)) (types : List Ty) (n : Nat) : Bool :=
  ns.length == types.length && ns.getLast? == some (some n) && types.getLast? == some .bytes

private def receive? (d : Document) : (e : Expr) → Option (Match d e)
  | .seq (.setBuffer (.var n)) (.seq (.setBuffer (.invoke id (.meter fs .buffer :: args))) tail) => do
    let ⟨f,found⟩ ← (d.functions.find? (·.name == id)).attach
    guard (f.result == [.bytes] && f.params.head?.any (·.2 == .bytes))
    if ok : privateBody f.body = true ∧ Simplify.admissibleList false 65536 args = true then
      let p : Site d := ⟨n,.direct,id,fs,args,f,found,ok.1,ok.2⟩
      return ⟨p,tail,rfl⟩
    else none
  | .seq (.setBuffer (.var n)) (.bind false ns (.invoke id (.meter fs .buffer :: args))
      (.seq (.setBuffer (.var k)) tail)) => do
    let ⟨f,found⟩ ← (d.functions.find? (·.name == id)).attach
    guard (resultSlot ns f.result k && f.params.head?.any (·.2 == .bytes))
    if ok : privateBody f.body = true ∧ Simplify.admissibleList false 65536 args = true then
      let p : Site d := ⟨n,.tuple ns k,id,fs,args,f,found,ok.1,ok.2⟩
      return ⟨p,tail,rfl⟩
    else none
  | _ => none

private structure Result (d : Document) (e : Expr) where
  term : Expr
  trace : Trace
  more : Bool
  valid : Edit d false e term

variable {d : Document} {e : Expr}

private def skip (d : Document) (e : Expr) : Result d e := ⟨e,.same,false,.refl ..⟩

/-- Return a marker for another pass only when two handoffs overlap.
    A longer run may keep some intermediate images without losing a check. -/
private def startsTarget : Expr → Bool
  | .seq (.meter _ (.setBuffer (.apply "overlay" [] [.buffer,_,_]))) _
  | .seq (.setBuffer (.invoke _ (.meter _ .buffer :: _))) _
  | .bind false _ (.invoke _ (.meter _ .buffer :: _)) _ => true
  | _ => false

private def forward (m : Match d e) (r : Result d m.tail) : Result d e :=
  let tuple := m.site.dest matches .tuple ..
  ⟨m.site.target r.term,.handoff tuple m.site.fees.length r.trace,
    (tuple && startsTarget m.tail) || r.more,
    Eq.mp (congrArg (fun old => Edit d false old (m.site.target r.term)) m.exactSite) (.feed m.site r.valid)⟩

private def producer (d : Document) (w : Bool) (ns : List (Option Nat)) : Expr → Expr → Bool
  | .invoke id _, .seq (.setBuffer (.var n)) tail =>
    !w && startsTarget tail && (d.functions.find? (·.name == id)).any (fun f => resultSlot ns f.result n)
  | _,_ => false

private def consume (d : Document) (go : (e : Expr) → Result d e) : (e : Expr) → Result d e
  | .seq (.setBuffer (.var n)) (.seq (.meter fs (.setBuffer
      (.apply "overlay" [] [.buffer,offset,value]))) tail) =>
    match Operand.overlay n offset value with
    | none => go _
    | some ⟨proof⟩ =>
      let rest := go tail
      ⟨.seq (.meter fs (.setBuffer (.apply "overlay" [] [.var n,offset,value]))) rest.term,
        .overlay fs.length rest.trace,rest.more,.update proof rest.valid⟩
  | e => match receive? d e with
    | some m => forward m (go m.tail)
    | none => go e

private def visit (d : Document) : Nat → (e : Expr) → Result d e
  | 0,e => skip d e
  | fuel+1,.bind w ns a u =>
    let first := visit d fuel a
    let rest := if producer d w ns a u then consume d (visit d fuel) u else visit d fuel u
    if first.trace.changed || rest.trace.changed then
      ⟨.bind w ns first.term rest.term,.pair first.trace rest.trace,first.more || rest.more,
        .bind first.valid rest.valid⟩
    else skip d _
  | fuel+1,.seq a b =>
    let first := visit d fuel a
    let rest := visit d fuel b
    if first.trace.changed || rest.trace.changed then
      ⟨.seq first.term rest.term,.pair first.trace rest.trace,first.more || rest.more,
        .seq first.valid rest.valid⟩
    else skip d _
  | fuel+1,.branch c a b =>
    let test := visit d fuel c
    let yes := visit d fuel a
    let no := visit d fuel b
    if test.trace.changed || yes.trace.changed || no.trace.changed then
      ⟨.branch test.term yes.term no.term,.branch test.trace yes.trace no.trace,
        test.more || yes.more || no.more,.branch test.valid yes.valid no.valid⟩
    else skip d _
  | fuel+1,.loop ks body =>
    let r := visit d fuel body
    if r.trace.changed then ⟨.loop ks r.term,.unary r.trace,r.more,.loop r.valid⟩
    else skip d _
  | fuel+1,.whileDo c u =>
    let test := visit d fuel c
    let body := visit d fuel u
    if test.trace.changed || body.trace.changed then
      ⟨.whileDo test.term body.term,.pair test.trace body.trace,test.more || body.more,
        .whileDo test.valid body.valid⟩
    else skip d _
  | fuel+1,.meter fs e =>
    let r := visit d fuel e
    if r.trace.changed then ⟨.meter fs r.term,.meter fs.length r.trace,r.more,.meter r.valid⟩
    else skip d _
  | _+1,e => skip d e

private def publish (e : Evidence) (r : Result e.document e.document.body) : Evidence :=
  ⟨e.source,{e.document with body := r.term},preserve e.proof r.valid⟩

/-- The depth cutoff preserves the original subtree. No estimated
    saving or use count is a premise of the simulation. -/
def optimize? (e : Evidence) : Option (Evidence × Trace) := do
  guard (e.document.functions.any fun f => f.result.length > 1 && f.result.getLast? == some .bytes)
  let one := visit e.document 2048 e.document.body
  guard one.trace.changed
  let out := publish e one
  if one.more then
    let two := visit out.document 2048 out.document.body
    if two.trace.changed then return (publish out two,.series one.trace two.trace)
  return (out,one.trace)

end Decompiler.High.Images
