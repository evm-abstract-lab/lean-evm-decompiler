import Decompiler.High.Flow.Primitive
import Decompiler.IR.Optimized.Values

namespace Decompiler.High.Flow

open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Dispatcher (Valid)

private def readWord (env : Locals) (a : Arg) := (a.word env).getD 0

private theorem bound_iff {env slots words} : arguments env slots = some words ↔
    (∀ a ∈ slots, (a.word env).isSome = true) ∧ slots.map (readWord env) = words := by
  induction slots generalizing words with
  | nil => change some [] = some words ↔ _; simp
  | cons a rest ih =>
    rw [arguments_cons,List.forall_mem_cons,List.map_cons]
    cases av : a.word env with
    | none => simp
    | some v =>
      have value : readWord env a = v := by simp [readWord,av]
      cases xs : arguments env rest with
      | none =>
        constructor
        · simp
        · rintro ⟨⟨_,all⟩,_⟩
          have success := (ih (words := rest.map (readWord env))).mpr ⟨all,rfl⟩
          simp_all
      | some tail =>
        obtain ⟨all,eq⟩ := ih.mp xs
        constructor
        · intro h
          have whole : v::tail = words := Option.some.inj h
          exact ⟨⟨rfl,all⟩, by simpa [value,eq] using whole⟩
        · rintro ⟨_,whole⟩
          exact congrArg some (by simpa [value,eq] using whole)

private theorem liftSub {env slots vs picked} (vals : arguments env slots = some vs)
    (uses : ∀ a ∈ picked, a ∈ slots) :
    arguments env picked = some (picked.map (readWord env)) :=
  bound_iff.mpr ⟨fun a m => (bound_iff.mp vals).1 a (uses a m),rfl⟩

theorem paidPush (p : Operation.PushOp) (imm : DecompilerBase.Formal.Imm) (v : UInt256) (width : Nat)
    (encoding : if p.width.val = 0 then v = 0 ∧ width = 1 else ∃ n, imm = some (v,n) ∧ width = n+1)
    (s : State) (pc : UInt256) (vs : List UInt256) (paid : Gas.baseCost .Osaka (.Push p) ≤ s.gasAvailable) :
    callOperation (.Push p) (raw s pc vs) ((raw s pc vs).consumeGas _ paid) imm =
      .ok (raw (deduct s (Gas.baseCost .Osaka (.Push p))) (pc+UInt256.ofNat width) (v::vs)) := by
  cases size : p.width.val with
  | zero =>
    simp only [size,if_true] at encoding
    rcases encoding with ⟨rfl,rfl⟩
    simp only [callOperation,stepF.push,size]; rfl
  | succ m =>
    simp only [size,Nat.succ_ne_zero,if_false] at encoding
    obtain ⟨n,rfl,rfl⟩ := encoding
    simp only [callOperation,stepF.push,size]; rfl

def push {src pc slots port} (p : Operation.PushOp) (imm : DecompilerBase.Formal.Imm)
    (site : Valid src pc (.Push p) imm) (cap : slots.length+1 ≤ 1024)
    (v : UInt256) (width : Nat) (encoding : if p.width.val = 0 then v = 0 ∧ width = 1
      else ∃ n, imm = some (v,n) ∧ width = n+1)
    (tail : Region src (pc + UInt256.ofNat width) (.literal v :: slots) port) : Region src pc slots port :=
  wiring site cap (fun _ _ => rfl) (fun s env vs _ vals h => by
    refine ⟨v::vs,?_,?_⟩
    · rw [arguments_cons,vals]; rfl
    · exact paidPush p imm v width encoding s pc vs h) tail

def pop {src pc x slots port} (site : Valid src pc .POP none) (cap : (x::slots).length ≤ 1024+1)
    (tail : Region src (pc+1) slots port) : Region src pc (x::slots) port :=
  wiring site cap (fun _ _ => rfl) (fun s env vs _ vals _ => by
    rw [arguments_cons] at vals
    cases xv : x.word env <;> simp [xv] at vals
    cases rem : arguments env slots <;> simp [rem] at vals
    subst vs
    exact ⟨_,rfl,rfl⟩) tail

def dup {src pc slots port} (d : Operation.DupOp) (x : Arg) (found : slots[d.idx.val]? = some x)
    (site : Valid src pc (.Dup d) none)
    (cap : slots.length+(.Dup d : Operation).pushArity ≤ 1024+(.Dup d : Operation).popArity)
    (tail : Region src (pc+1) (x::slots) port) : Region src pc slots port :=
  wiring site cap (fun _ _ => rfl) (fun s env vs _ vals h => by
    obtain ⟨all,rfl⟩ := bound_iff.mp vals
    have mem : x ∈ slots := List.mem_of_getElem? found
    refine ⟨readWord env x :: slots.map (readWord env),?_,?_⟩
    · apply bound_iff.mpr
      exact ⟨by simpa using And.intro (all x mem) all,rfl⟩
    · simp only [callOperation,stepF.dup,raw,List.getElem?_map,found,Option.map_some]
      rfl) tail

def swap {src pc slots after port} (d : Operation.SwapOp) (found : slots.exchange 0 (d.idx.val+1) = some after)
    (site : Valid src pc (.Swap d) none)
    (cap : slots.length+(.Swap d : Operation).pushArity ≤ 1024+(.Swap d : Operation).popArity)
    (tail : Region src (pc+1) after port) : Region src pc slots port :=
  wiring site cap (fun _ _ => rfl) (fun s env vs _ vals h => by
    obtain ⟨all,rfl⟩ := bound_iff.mp vals
    have uses : ∀ a ∈ after, a ∈ slots := by
      unfold List.exchange at found
      cases hx : slots[0]? <;> simp [hx] at found
      cases hy : slots[d.idx.val+1]? <;> simp [hy] at found
      subst after
      intro a h
      rcases List.mem_or_eq_of_mem_set h with h|rfl
      · rcases List.mem_or_eq_of_mem_set h with h|rfl
        · exact h
        · exact List.mem_of_getElem? hy
      · exact List.mem_of_getElem? hx
    refine ⟨_,liftSub vals uses,?_⟩
    have same := Decompiler.IR.Optimized.Values.exchange_map (readWord env) slots 0 (d.idx.val+1)
    rw [found] at same
    simp only [callOperation,stepF.swap,raw,← same,Option.map_some]
    rfl) tail

def destination {src pc slots port} (site : Valid src pc .JUMPDEST none) (cap : slots.length ≤ 1024)
    (tail : Region src (pc+1) slots port) : Region src pc slots port :=
  wiring site cap (fun _ _ => rfl) (fun _ _ vs _ vals _ => ⟨vs,vals,rfl⟩) tail

def sourcePC {src pc slots port} (site : Valid src pc .PC none) (cap : slots.length+1 ≤ 1024)
    (tail : Region src (pc+1) (.literal pc::slots) port) : Region src pc slots port :=
  wiring site cap (fun _ _ => rfl) (fun _ env vs _ vals _ => by
    refine ⟨pc::vs,?_,rfl⟩
    rw [arguments_cons,vals]; rfl) tail

end Decompiler.High.Flow
