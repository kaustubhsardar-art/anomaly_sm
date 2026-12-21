module

public import Mathlib
public import EmergentPhysics.Foundations.Substrate
public import EmergentPhysics.Foundations.Entropy
public import EmergentPhysics.Foundations.Flux
public import EmergentPhysics.ParticlePhysics.Hypercharge

@[expose] public section

/-!
# A model that satisfies every axiom of theory v4

Every GREEN test is a theorem about all models of the axioms. This file
builds one concrete model, so the axioms are consistent: the theory has at
least one universe in which every test passes.

The model: four cells on a ring, two ER bridges (0–1 and 2–3), one unit of
charge on cell 0 flowing to cell 1, and one Standard Model generation.
-/

namespace EmergentPhysics.Model

open EmergentPhysics.Emergent EmergentPhysics.Entropy EmergentPhysics.Hypercharge

/-- Ring neighbors on four cells. -/
def ringAdj (a b : Fin 4) : Prop := b = a + 1 ∨ a = b + 1

/-- Axiom 1: a local substrate. -/
def ring : Substrate where
  Cell      := Fin 4
  adj       := ringAdj
  dependsOn := fun c => {c' | c' = c ∨ ringAdj c c'}

theorem ring_local : Local ring := by
  intro c c' h
  change c' = c ∨ ringAdj c c' at h
  exact h

/-- Axioms 2 and 5: ER bridges, monogamous. -/
def bridges : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}

theorem bridges_monogamous : Monogamous bridges := by
  unfold Monogamous bridges
  decide

/-- Axiom 6: charge on the lattice and its flux. -/
def ρ : Fin 4 → ℤ := fun c => if c = 0 then 1 else 0

def J : Fin 4 → Fin 4 → ℤ := fun a b =>
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

theorem J_antisymm : Flux.Antisymm J := by
  unfold Flux.Antisymm J
  decide

theorem J_outflow : ∀ c, ∑ c', max (J c c') 0 ≤ ρ c := by
  unfold J ρ
  decide

/-- Axioms 3 and 4: one anomaly-free generation with a charged electron. -/
theorem sm_charges : AnomalyFree 1 (-4) 2 (-3) 6 ∧ (6 : ℤ) ≠ 0 := by
  norm_num [AnomalyFree]

/-- The theory passes all tests in this model: the v4 axioms hold together,
    and the main consequences follow. -/
theorem v4_consistent :
    Local ring ∧ Monogamous bridges ∧ Flux.Antisymm J ∧
      (∀ c, ∑ c', max (J c c') 0 ≤ ρ c) ∧ AnomalyFree 1 (-4) 2 (-3) 6 ∧
      -- consequences
      (∀ n c c', c' ∈ influence ring n c → Reach ring n c c') ∧
      (∀ c, S bridges {c} ≤ 1) ∧
      Flux.total (Flux.step ρ J) = Flux.total ρ ∧
      (∀ c, 0 ≤ Flux.step ρ J c) := by
  exact ⟨ring_local, bridges_monogamous, J_antisymm, J_outflow, sm_charges.1,
    light_cone ring ring_local,
    v3_qubit_bound bridges bridges_monogamous,
    Flux.step_conserves J_antisymm ρ,
    Flux.nonneg_preserved J_antisymm ρ J_outflow⟩

end EmergentPhysics.Model
