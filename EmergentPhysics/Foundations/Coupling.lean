module

public import Mathlib
public import EmergentPhysics.Foundations.Substrate
public import EmergentPhysics.Foundations.Flux

@[expose] public section

/-!
# Closing the last review gaps: laws from the rules, real no-signaling,
# and a model of any size
-/

namespace EmergentPhysics.Coupling

open EmergentPhysics.Emergent

/-- Test 77 (GREEN): Newton's third law *is* rule 6. Treat momentum as the
    conserved quantity and pair impulses as its flux; rule 6's theorem then
    gives momentum conservation for any number of bodies and ticks. -/
theorem momentum_from_rule6 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℤ)
    (impulses : ℕ → ι → ι → ℤ) (third_law : ∀ n, Flux.Antisymm (impulses n)) (n : ℕ) :
    Flux.total (Flux.run p impulses n) = Flux.total p :=
  Flux.run_conserves p impulses third_law n

/-- Test 78 (GREEN): real no-signaling. Whatever Bob does to his cell, under
    any local update rule, Alice's cell after n ticks is unchanged unless Bob
    is inside her light cone. This uses causality (3b), not the definition of
    bridges. -/
theorem bob_cannot_signal {S : Substrate} {V : Type} [DecidableEq S.Cell] (D : Dyn S V)
    (n : ℕ) (alice bob : S.Cell) (hfar : bob ∉ influence S n alice)
    (s : S.Cell → V) (x : V) :
    D.evolve n (Function.update s bob x) alice = D.evolve n s alice := by
  apply causality D n alice
  intro c hc
  have hne : c ≠ bob := fun h => hfar (h ▸ hc)
  simp [Function.update, hne]

/-- A ring of any size n + 3. -/
def ringN (n : ℕ) : Substrate where
  Cell      := Fin (n + 3)
  adj       := fun a b => b = a + 1 ∨ a = b + 1
  dependsOn := fun c => {c' | c' = c ∨ (c' = c + 1 ∨ c = c' + 1)}

/-- Test 79 (GREEN): rule 1 holds on a ring of every size, not just 4. -/
theorem ringN_local (n : ℕ) : Local (ringN n) := by
  intro c c' h
  exact h

/-- Test 80 (GREEN): on a ring of any size, charge flowing one step around
    the ring (one unit from each cell to the next) satisfies rule 6 and is
    conserved. -/
def circulate (n : ℕ) : Fin (n + 3) → Fin (n + 3) → ℤ := fun a b =>
  (if b = a + 1 then 1 else 0) - (if a = b + 1 then 1 else 0)

theorem circulate_antisymm (n : ℕ) : Flux.Antisymm (circulate n) := by
  intro a b
  unfold circulate
  ring

theorem circulate_conserves (n : ℕ) (ρ : Fin (n + 3) → ℤ) :
    Flux.total (Flux.step ρ (circulate n)) = Flux.total ρ :=
  Flux.step_conserves (circulate_antisymm n) ρ

end EmergentPhysics.Coupling
