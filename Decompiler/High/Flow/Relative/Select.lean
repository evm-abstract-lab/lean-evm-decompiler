import Decompiler.High.Flow.Relative.Digits
import Decompiler.High.Flow.MemoryTable
import Decompiler.High.Flow.Bounds
import Decompiler.High.Flow.CheckedDecode

namespace Decompiler.High.Flow.Relative.Digits
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured
open Immutable (Holds Image)
open Dispatcher (Valid)

structure Selection (i : Image) (p : Arg) where
  values : List Nat
  first : Nat
  mem : first ∈ values
  known : ∀ {src base env mem off}, Holds src base env i mem → p.word env = some off →
    (MachineState.readWord mem off.toNat).toNat % 2^32 ∈ values

/-- Re-establish the old label and the operand of the increment before
    the three writes. They need not have disjoint addresses. -/
def select? (p : Arg) : (i : Image) → Option (Selection i p)
  | .store (.store (.store (.arithmetic prev .add (.literal delta) x y) q value)
      r (.literal a)) s (.literal b) => do
    let pointer ← Immutable.forward? q prev
    let old ← Immutable.forward? p prev
    let .literal key := old.value | none
    if ok : delta.toNat < 256 ∧ pointer.value = x ∧ y = value ∧ old.value = .literal key then
      guard (a.toNat < 65536 && b.toNat < 65536)
      let vals := casesOf key delta a b
      guard (vals.length ≤ 1536)
      let first ← vals.head?
      if found : first ∈ vals then
        return ⟨vals, first, found, by
          intro src base env mem off data loc
          cases data with
          | store last sz bz =>
            cases last with
            | store mid rz az =>
              cases mid with
              | store first qz val =>
                cases first with
                | arithmetic h dd xx yy =>
                  cases dd
                  cases az
                  cases bz
                  obtain ⟨tiny,equ,eqv,eqw⟩ := ok
                  have xread := pointer.read h qz
                  rw [equ] at xread
                  cases xx.symm.trans xread
                  rw [eqv] at yy
                  cases yy.symm.trans val
                  have word := old.read h loc
                  rw [eqw] at word
                  cases word
                  exact complete _ _ _ _ _ _ _ _ tiny⟩
      else none
    else none
  | _ => none

private theorem lowBits (x : UInt256) :
    ((UInt256.ofNat 0xffffffff).land x).toNat = x.toNat % 2^32 := by
  change ((2^32-1 &&& x.toNat) % UInt256.size) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

structure Mask (src : ByteArray) (pc : UInt256) where
  step : PushStep src (pc+1) (UInt256.ofNat 0xffffffff)
  test : Valid src (pc+1+UInt256.ofNat step.width) .AND none

def mask? (src : ByteArray) (pc : UInt256) : Option (Mask src pc) := do
  let ⟨v,step⟩ ← pushAt? src (pc+1)
  if eq : v = UInt256.ofNat 0xffffffff then
    let ⟨(.CompBit .AND,none),site⟩ ← fetchSite? src (pc+1+UInt256.ofNat step.width) | none
    return ⟨eq ▸ step,by subst v; exact site⟩
  else none

def Mask.addr {src pc} (m : Mask src pc) := pc+1+UInt256.ofNat m.step.width

private def bitwise {src pc i p port} (m : Mask src pc) (hint : Selection i p)
    (rest : List Arg) (n : Nat) (room : rest.length+2 ≤ 1024)
    (free : Fresh (n+1) rest) (safe : floor port ≤ n)
    (tail : Region src (m.addr+1) (.choices (n+1) hint.values :: rest) port)
    (low : Nat) (member : low ∈ hint.values) :
    Region src m.addr (.literal 0xffffffff :: .fragment n 32 low :: rest) port :=
  calculationAs (binaryRule .and).metered m.test [.literal 0xffffffff,.fragment n 32 low] rest
    rfl (by change rest.length+2+1 ≤ 1024+2; omega)
    (n+1) free (by omega) (.choices (n+1) hint.values) (by
      intro env xs read
      rw [arguments_cons,arguments_cons] at read
      cases got : Arg.word env (.fragment n 32 low) <;>
        simp [got,arguments,show Arg.word env (.literal 0xffffffff) = some 0xffffffff from rfl] at read
      rename_i x
      subst xs
      refine Arg.choices_word.mpr ⟨by simp [List.lookup],?_⟩
      change ((UInt256.ofNat 0xffffffff).land x).toNat ∈ _
      rw [lowBits,(Arg.fragment_word.mp got).2]
      exact member) tail

def masked {src pc i p port} (m : Mask src pc) (hint : Selection i p)
    (rest : List Arg) (n : Nat) (room : rest.length+2 ≤ 1024)
    (free : Fresh (n+1) rest) (safe : floor port ≤ n)
    (tail : Region src (m.addr+1) (.choices (n+1) hint.values :: rest) port)
    (low : Nat) (member : low ∈ hint.values) :
    Region src (pc+1) (.fragment n 32 low :: rest) port :=
  push m.step.op m.step.imm m.step.site room _ _ m.step.encoding
    (bitwise m hint rest n room free safe tail low member)

/-- The low bits are supplied by the actual memory read in the proof.
    The emitted code is independent of that choice. -/
def readMasked {src pc i p port} (site : Valid src pc .MLOAD none)
    (m : Mask src pc) (hint : Selection i p)
    (rest : List Arg) (n : Nat) (room : rest.length+2 ≤ 1024)
    (fresh : Fresh n rest) (free : Fresh (n+1) rest) (safe : floor port ≤ n)
    (tail : Region src (m.addr+1) (.choices (n+1) hint.values :: rest) port) :
    Packed.Committed src pc (p::rest) port i where
  body := .bind false [some n] (.meter [.memory 3 (Bytes.operand p) (.const 32) 0]
    (Bytes.unpackWord (Bytes.slice .buffer p (.literal 32))))
    (masked m hint rest n room free safe tail hint.first hint.mem).body
  closes := by
    intro d s env ks vs r vals base image sc inside
    have fits : vs.length+Operation.MLOAD.pushArity ≤ 1024+Operation.MLOAD.popArity := by
      rw [argLength vals];change rest.length+1+1 ≤ 1024+1;omega
    rw [arguments_cons] at vals
    cases pos : p.word env <;> simp [pos] at vals
    cases kept : arguments env rest <;> simp [kept] at vals
    rename_i off ws
    subst vs
    let x := MachineState.readWord s.memory off.toNat
    let k := masked m hint rest n room free safe tail (x.toNat % 2^32) (hint.known image pos)
    let source := (instruction r site fits).trans (Bytes.sourceLoad s pc off ws)
    refine Bytes.bindRead k fresh safe r site (fun _ _ => rfl) kept
      (Bytes.quoteRead s 3 0 pos (show Arg.word env (.literal 32) = some 32 from rfl))
      source (Bytes.load_eval (Bytes.paidReady r _ _) pos) ?_ sc inside
    exact Arg.fragment_word.mpr ⟨by simp [List.lookup],rfl⟩

end Decompiler.High.Flow.Relative.Digits
