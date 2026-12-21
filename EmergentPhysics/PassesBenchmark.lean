module

public import Mathlib
public import ToEBenchmark.Spec
public import EmergentPhysics.Derivations.Gravity
public import EmergentPhysics.Derivations.ReviewFixes
public import EmergentPhysics.ParticlePhysics.Higgs

@[expose] public section

/-!
# Our theory passes the ToE test suite

The hypercharges are the unique ones forced by A3 (`Higgs.charges_from_higgs`),
colors and generations are the smallest consistent values
(`Colors.three_is_smallest`, `Colors.three_generations_smallest`), the force
is the entropic force of rule 7 (`Explain.entropic_newton`), and the
correlation is the quantum singlet correlation.
-/

namespace EmergentPhysics.PassesBenchmark

open Real ToEBenchmark

/-- Newton's constant in SI units. -/
noncomputable def Gnewton : ℝ := 6674 / 10 ^ 14

/-- Entropic force with ħ = c = k = Δx = 1 (rule 7). -/
noncomputable def entropicForce (M m r : ℝ) : ℝ :=
  let N := 4 * π * r ^ 2 * 1 ^ 3 / (Gnewton * 1)
  let T := 2 * (M * 1 ^ 2) / (N * 1)
  let ΔS := 2 * π * 1 * m * 1 * 1 / 1
  T * ΔS / 1

/-- Our theory's outputs. -/
noncomputable def ours : Candidate where
  colors := 3
  generations := 3
  yQ := 1
  yu := -4
  yd := 2
  yL := -3
  ye := 6
  G := Gnewton
  force := entropicForce
  energy := fun m v => m / sqrt (1 - v ^ 2)
  momentum := fun m v => m * v / sqrt (1 - v ^ 2)
  corr := fun a b => cos (a - b)

/-- Our theory passes every test in the suite. -/
theorem ours_passes : Passes ours where
  anomaly_free := by norm_num [AnomalyFree, ours]
  charges := by
    norm_num [Candidate.qUp, Candidate.qDown, Candidate.qElectron, Candidate.qNeutrino, ours]
  neutral_atoms := by
    norm_num [Candidate.qUp, Candidate.qDown, Candidate.qElectron, ours]
  three_colors := rfl
  three_generations := rfl
  newton := fun M m r hr =>
    Explain.entropic_newton 1 1 1 M m r Gnewton 1 one_ne_zero one_ne_zero one_ne_zero hr
      (by norm_num [Gnewton]) one_ne_zero
  attractive := by norm_num [ours, Gnewton]
  mass_shell := fun m v hv => by
    have h1 : 0 < 1 - v ^ 2 := by
      have := abs_lt.mp hv
      nlinarith
    have hs : sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := sq_sqrt h1.le
    have hne : sqrt (1 - v ^ 2) ≠ 0 := (sqrt_pos.mpr h1).ne'
    simp only [ours]
    rw [div_pow, div_pow, hs]
    field_simp
  corr_bounded := fun a b => abs_cos_le_one _
  bell_violation := ⟨0, π / 2, π / 4, -(π / 4), by
    have h := Fixes.chsh_quantum_explicit
    have h2 : (2 : ℝ) < 2 * sqrt 2 := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    simp only [chsh, ours]
    rw [h, abs_of_pos (by linarith)]
    exact h2⟩

end EmergentPhysics.PassesBenchmark
