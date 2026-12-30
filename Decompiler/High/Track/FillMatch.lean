import Decompiler.High.Track.FillSafe

/-!
The syntax search proposes a row and its register numbering. Replay the
complete loop, including every fee and both transfers, before using any
information beyond it. A failed match leaves the general scanner available.
-/
namespace Decompiler.High.Track.WordFill
open EvmLang EvmLang.High EvmSemantics EVM

private def proposal (p : Nat) (types : List Ty) : EvmLang.High.Expr → Option Plan
  | .bind false _ (.meter first
      (.bind false _ (.meter sample (.apply name _ _))
        (.seq (.meter store _)
          (.bind false _ (.meter index (.apply _ _ [.literal (.uint stride),_]))
            (.bind false _ (.meter cursor _)
              (.meter check (.branch (.apply _ _ [.var last,_]) _ _))))))) _ =>
    some ⟨⟨name,stride,sample,store,index,cursor,check⟩,first,types,p,last⟩
  | _ => none

structure Result (q : Context) (e : EvmLang.High.Expr) where
  lo : Nat
  valid : Prefix q.holds e e (fun m x _ => (before q lo).holds m x)

private def analyze (q : Context) (ns : List (Option Nat)) (fees : List Fee)
    (u : EvmLang.High.Expr) (head : EvmLang.High.Expr) :
    Option (Result q (.bind false ns (.meter fees head) u)) := do
  let .bind true [some p,_] (.tuple [dst,input]) (.loop types body) := head | none
  let plan ← proposal p types body
  let ⟨(lo,hi),start⟩ ← (Fact.atom q dst).info.interval?.attach
  let ⟨(a,b),stop⟩ ← (q.get plan.last).interval?.attach
  let tail ← passive? 32 u
  if ok : head = plan.run dst input ∧ independent plan.read = true ∧ plan.last < plan.reg ∧
      Simplify.admissibleList true limit [dst,input] = true ∧ hi+32 < UInt256.size ∧
      b+32 ≤ UInt256.size then
    return ⟨lo,by
      obtain ⟨eq,safe,early,args,room,fits⟩ := ok
      rw [eq]
      exact fill (q := q) (ns := ns) (fees := fees) args start room stop fits safe early tail.down⟩
  else none

def check? (q : Context) : (e : EvmLang.High.Expr) → Option (Result q e)
  | .bind false ns (.meter fees head) u => analyze q ns fees u head
  | _ => none

end Decompiler.High.Track.WordFill
