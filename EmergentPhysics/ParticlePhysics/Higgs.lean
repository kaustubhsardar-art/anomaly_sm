module

public import Mathlib
public import EmergentPhysics.ParticlePhysics.Hypercharge

@[expose] public section

/-!
# Rule 4, v6: charges from the Higgs, not from a typed-in unit

Old rule 4 said "the electron has one unit of charge". That is an input.
New rule 4: one Higgs doublet gives every fermion its mass, and the vacuum
is electrically neutral (so the photon stays massless).

Charges are written as 6 × hypercharge: q (Q_L), u (u^c), d (d^c), l (L),
e (e^c), h (Higgs). The mass terms Q H̃ u^c, Q H d^c and L H e^c must have
zero total hypercharge.
-/

namespace EmergentPhysics.Higgs

open EmergentPhysics.Hypercharge

/-- Gauge-invariant Higgs mass terms for up quarks, down quarks and leptons. -/
def Yukawa (q u d l e h : ℤ) : Prop :=
  q + h + u = 0 ∧ q - h + d = 0 ∧ l - h + e = 0

/-- The neutral Higgs component (T₃ = −½) has zero electric charge:
    −½ + h/6 = 0. In units of 6Y this is h = 3. -/
def NeutralVacuum (h : ℤ) : Prop := h = 3

/-- Test 81 (GREEN): anomaly freedom + Higgs masses + neutral vacuum fix every
    hypercharge. No charge is put in by hand, and there is no u ↔ d ambiguity. -/
theorem charges_from_higgs (q u d l e h : ℤ) (ha : AnomalyFree q u d l e)
    (hy : Yukawa q u d l e h) (hv : NeutralVacuum h) :
    q = 1 ∧ u = -4 ∧ d = 2 ∧ l = -3 ∧ e = 6 := by
  obtain ⟨_, h2, hg, _⟩ := ha
  obtain ⟨y1, y2, y3⟩ := hy
  unfold NeutralVacuum at hv
  omega

/-- Test 82 (GREEN): the solution exists, so the new rule 4 is consistent with
    the anomaly conditions, including the cubic one. -/
theorem higgs_solution_exists :
    AnomalyFree 1 (-4) 2 (-3) 6 ∧ Yukawa 1 (-4) 2 (-3) 6 3 ∧ NeutralVacuum 3 := by
  norm_num [AnomalyFree, Yukawa, NeutralVacuum]

/-- Superseded by 81: without the neutral-vacuum condition the overall scale
    is free (here every charge doubled), so the unit would still be an input. -/
theorem without_vacuum_scale_free :
    AnomalyFree 2 (-8) 4 (-6) 12 ∧ Yukawa 2 (-8) 4 (-6) 12 6 ∧ ¬ NeutralVacuum 6 := by
  norm_num [AnomalyFree, Yukawa, NeutralVacuum]

/-- Test 83 (GREEN): the old observation "the electron is charged" is now a
    consequence. Electric charges, Q = T₃ + Y, come out as
    u = 2/3, d = −1/3, ν = 0, e = −1. -/
theorem electron_charge_derived (q u d l e h : ℤ) (ha : AnomalyFree q u d l e)
    (hy : Yukawa q u d l e h) (hv : NeutralVacuum h) :
    (1 / 2 + (q : ℚ) / 6 = 2 / 3) ∧ (-1 / 2 + (q : ℚ) / 6 = -1 / 3) ∧
    (1 / 2 + (l : ℚ) / 6 = 0) ∧ (-1 / 2 + (l : ℚ) / 6 = -1) ∧ e ≠ 0 := by
  obtain ⟨hq, -, -, hl, he⟩ := charges_from_higgs q u d l e h ha hy hv
  subst hq hl he
  norm_num

/-- Test 84 (GREEN): exact charge quantization. The proton (uud) and the
    electron have exactly opposite charge, so atoms are neutral. -/
theorem proton_electron_opposite (q u d l e h : ℤ) (ha : AnomalyFree q u d l e)
    (hy : Yukawa q u d l e h) (hv : NeutralVacuum h) :
    2 * (1 / 2 + (q : ℚ) / 6) + (-1 / 2 + (q : ℚ) / 6) = -(-1 / 2 + (l : ℚ) / 6) := by
  obtain ⟨hq, -, -, hl, -⟩ := charges_from_higgs q u d l e h ha hy hv
  subst hq hl
  norm_num

end EmergentPhysics.Higgs
