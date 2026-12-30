import Batteries.Tactic.OpenPrivate
import Decompiler.High.Flow.Regions
import Decompiler.High.Flow.BranchSeries

/-!
Compile the same long sequence of conditional updates once per caller
height. A cached region can omit restrictions on the saved labels only
when the original arguments remain stable through the whole region.
The continuation is checked again against the actual, stronger layout.
-/
namespace Decompiler.High.Flow.Routes.Series
open EvmSemantics EVM EvmLang EvmLang.High DecompilerBase.Structured Loops
open private spend from Decompiler.High.Flow.Engine

private def relax : Arg → Arg
  | .choices n _ => .local n
  | a => a

private theorem relax_read {env args vs} (read : arguments env args = some vs) :
    arguments env (args.map relax) = some vs := by
  induction args generalizing vs with
  | nil => exact read
  | cons a args ih =>
    rw [arguments_cons] at read
    cases av : a.word env <;> simp [av] at read
    cases tail : arguments env args <;> simp [tail] at read
    rename_i x ws
    subst vs
    have good : (relax a).word env = some x := by
      cases a with
      | choices => simp [relax,Arg.word,(Arg.choices_word.mp av).1]
      | _ => exact av
    rw [List.map_cons,arguments_cons,good,ih tail]
    rfl

private def resultPort (finish : UInt256) (hold : Saved) : Port :=
  ⟨⟨finish,[.any],hold⟩,none,[],{}⟩

/-- Specialize an entire checked computation that returns one result
    above its unchanged inputs. The weaker view omits return-label
    refinements. Stability keeps the original witness in scope through
    every binding, so the stronger port receives the same exact words. -/
private def specialize {src pc finish} (weak strong : Saved)
    (same : weak.args = strong.args.map relax) (limit : strong.limit = weak.limit)
    (body : Region src pc weak.args (some (resultPort finish weak))) :
    Region src pc strong.args (some (resultPort finish strong)) where
  body := body.body
  closes := by
    intro d s env ks vs r vals sc inside
    have input : arguments env weak.args = some vs := same ▸ relax_read vals
    let inner : Scope src (some (resultPort finish weak)) d := {
      cut := sc.cut
      values := sc.values
      valid := fun current stack => sc.valid current stack ∧ Stable weak.limit env current
      extend := by
        intro added current stack ok safe
        have size : floor (some (resultPort finish weak)) = weak.limit := by simp [floor,resultPort]
        refine ⟨sc.extend _ _ _ ok.1 ?_,ok.2.extend _ (size ▸ safe)⟩
        simpa [floor,resultPort,limit] using safe
      arrive := by
        rintro _ eq _ t current stack xs kept live fixed saved ok
        cases eq
        have old : arguments env weak.args = some kept :=
          (ok.2 weak (Nat.le_refl _)).symm.trans saved
        have exactWords : vs = kept := Option.some.inj (input.symm.trans old)
        have restored : arguments current strong.args = some kept :=
          (ok.2 strong (Nat.le_of_eq limit)).trans (exactWords ▸ vals)
        exact sc.arrive _ rfl rfl t current stack xs kept live fixed restored ok.1
      forward := by intro h eq; cases eq; intro route mem; contradiction
      leave := by intro q impossible; contradiction }
    exact body.closes d s env ks vs r input inner ⟨inside,.refl⟩

structure Entry (src : ByteArray) where
  pc : UInt256
  finish : UInt256
  weak : Saved
  checked : Block src pc weak.args (some (resultPort finish weak))

def prepare (start last : Nat) {src} (graph : SourceInfo src) (g : Group) (budget : Nat) :
    Attempt (Std.HashMap Nat (Entry src)) := do
  let mut out : Std.HashMap Nat (Entry src) := {}
  let fresh := 2*(g.width+1)
  for r in g.entries do
    if r.pc.toNat != start || out.contains r.fixed.length then continue
    let words := (parameters r).map relax
    if ok : ∀ a ∈ words, ∀ n, a.binding = some n → n < fresh then
      let weak := Saved.mk words fresh ok
      let finish := UInt256.ofNat last
      let checked ← compileAt graph {} (some (resultPort finish weak)) [] (r.pc+1) words fresh budget
      unless checked.sites.returns do throw {pc := start,reason := "no checked result"}
      out := out.insert r.fixed.length ⟨r.pc+1,finish,weak,checked⟩
  return out

def compile {src} (graph : SourceInfo src) (memo : Std.HashMap Nat (Entry src))
    (port : Port) (pc : UInt256) (slots : List Arg) (fresh budget : Nat) :
    Attempt (Block src pc slots (some port)) := do
  if let some k := memo[slots.length]? then
    if ok : k.pc = pc ∧ k.weak.args = slots.map relax ∧ fresh = k.weak.limit ∧
        port.exit = none ∧ floor (some port) ≤ fresh ∧ (∀ a ∈ slots, ∀ n, a.binding = some n → n < fresh) then
      spend pc (1 + slots.length / 16)
      let ⟨address,layout,limit,closed,safe,below⟩ := ok
      let strong := Saved.mk slots fresh below
      let prefixBlock := specialize k.weak strong layout limit k.checked.region
      let chosen := layoutAt graph.targets k.finish [.local fresh] fresh strong
      let p := chosen.2
      let tail ← compileAt graph {} (some port) [] k.finish (.local fresh :: slots)
        (fresh+1) (budget-k.checked.sites.weight)
      let code := join (outerPort := some port) (pc := pc) p safe (Nat.le_refl _)
        (by simp only [Option.bind_some,closed]; exact address ▸ prefixBlock) tail.region
      return ⟨code,.shared k.checked.sites tail.sites⟩
  compileAt graph {} (some port) [] pc slots fresh budget

end Decompiler.High.Flow.Routes.Series
