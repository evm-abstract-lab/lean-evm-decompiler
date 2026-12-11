import Decompiler.Reading.ByteCanonicalNames

namespace Decompiler.Reading.ByteCanonical.Names

open EvmSemantics MemoryBytes

def aliasPair? (names : ScalarNames.Names) (bind : SSA.Ref → Option Expr)
    (pc : Nat) : Option (Expr × Nat) :=
  (bind (.word pc)).map fun expression =>
    (Scalars.normalize (expression.substitute (ScalarNames.expandRef names)),pc)

/-- Recover a name for an already bound local scalar after byte preparation
    exposed its pure expression. The frontend supplies only locally retained,
    dynamically available source sites; this helper never emits a binding or
    claims that an arbitrary source PC is available at every later use. -/
def withAliases (names : ScalarNames.Names) (sites : List Nat)
    (bind : SSA.Ref → Option Expr) : ScalarNames.Names :=
  names ++ sites.filterMap (aliasPair? names bind)

theorem withAliases_lookup_original (names : ScalarNames.Names) (sites : List Nat)
    (bind : SSA.Ref → Option Expr) (expression : Expr) (pc : Nat)
    (found : ScalarNames.lookup names expression = some pc) :
    ScalarNames.lookup (withAliases names sites bind) expression = some pc := by
  rw [withAliases,lookup_append,found]

/-- Both equations are required: original names agree with their authoritative
    lookup, and each supplied alias agrees with its own saved word. In
    particular, a shadowed old list member supplies neither justification. -/
theorem withAliases_agrees (env : SSA.Ref → UInt256) (names : ScalarNames.Names)
    (sites : List Nat) (bind : SSA.Ref → Option Expr)
    (agrees : ScalarNames.Agrees env names)
    (bound : ∀ ref expression, bind ref = some expression → expression.eval env = some (env ref)) :
    ScalarNames.Agrees env (withAliases names sites bind) := by
  intro expression pc found
  rw [withAliases,lookup_append] at found
  cases original : ScalarNames.lookup names expression with
  | some previous =>
      simp only [original] at found
      cases found
      exact agrees expression pc original
  | none =>
      simp only [original] at found
      have member := lookup_mem _ expression pc found
      obtain ⟨site,_,selected⟩ := List.mem_filterMap.mp member
      cases source : bind (.word site) with
      | none => simp [aliasPair?,source] at selected
      | some value =>
          have equal : Scalars.normalize (value.substitute (ScalarNames.expandRef names)) = expression ∧ site = pc := by
            simpa only [aliasPair?,source,Option.map_some,Option.some.injEq,Prod.mk.injEq] using selected
          rcases equal with ⟨rfl,rfl⟩
          rw [Scalars.normalize_eval,
            Expr.substitute_sound env (ScalarNames.expandRef names) (ScalarNames.expandRef_eval env names agrees)]
          exact bound (.word site) value source

end Decompiler.Reading.ByteCanonical.Names
