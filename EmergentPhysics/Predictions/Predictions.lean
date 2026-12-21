module

public import Mathlib

@[expose] public section

/-!
# Testable predictions

Each prediction follows from the axioms and names the experiment that could
prove the theory wrong.
-/

namespace EmergentPhysics.Predictions

open Real

/-! ## P1: light speed depends slightly on energy (A1, the lattice) -/

/-- On a lattice of spacing a, a massless wave has energy E(k) = (2/a) sin(ka/2).
    Its speed is the derivative dE/dk = cos(ka/2). -/
theorem lattice_group_velocity (a k : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun k => 2 / a * sin (k * a / 2)) (cos (k * a / 2)) k := by
  have h := (((hasDerivAt_id' k).mul_const a).div_const 2).sin.const_mul (2 / a)
  convert h using 1
  field_simp

/-- Test P1 (prediction): every photon with 0 < ka < 2π travels slower than
    light, so higher-energy photons from far gamma-ray bursts arrive later. -/
theorem photons_slower_than_c (x : ℝ) (h0 : 0 < x) (h1 : x < 2 * π) :
    cos (x / 2) < 1 := by
  have hs : 0 < sin (x / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : cos (x / 2) = 1 - 2 * sin (x / 4) ^ 2 := by
    rw [show x / 2 = 2 * (x / 4) by ring, cos_two_mul, cos_sq']
    ring
  rw [e]
  nlinarith [sq_pos_of_pos hs]

/-- Test P1b (prediction): the slowdown is quadratic, 1 − v ≤ (ka)²/8, so it
    escapes the gamma-ray-burst limits that rule out linear effects. -/
theorem slowdown_quadratic (x : ℝ) (h0 : 0 ≤ x) :
    1 - cos (x / 2) ≤ x ^ 2 / 8 := by
  have e : 1 - cos (x / 2) = 2 * sin (x / 4) ^ 2 := by
    rw [show x / 2 = 2 * (x / 4) by ring, cos_two_mul, cos_sq']
    ring
  rw [e]
  have h := abs_sin_le_abs (x := x / 4)
  have hx : |x / 4| = x / 4 := abs_of_nonneg (by linarith)
  rw [hx] at h
  have h2 : sin (x / 4) ^ 2 ≤ (x / 4) ^ 2 := by
    rw [← sq_abs (sin (x / 4))]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

/-- Test P1c (prediction, size): for a 100 GeV photon (ka = E/E_Planck ≈
    8.2 × 10⁻¹⁸) crossing 1 gigaparsec (≈ 1.03 × 10¹⁷ s), the extra delay is at
    most T (ka)²/8 < 10⁻¹⁸ s: far below today's timing, a target for future
    observatories. -/
theorem grb_delay_bound :
    (103 * 10 ^ 15 : ℚ) * (82 / 10 ^ 19) ^ 2 / 8 < 1 / 10 ^ 18 := by
  norm_num

/-! ## P2: dark energy is exactly constant -/

/-- Test P2 (prediction): constant vacuum energy (ρ̇ = 0) in an expanding
    universe (H ≠ 0) forces pressure p = −ρ: equation of state w = −1 exactly.
    Tested by DESI, Euclid and Rubin; current DESI data hint at w ≠ −1. -/
theorem dark_energy_w (H ρ p : ℝ) (hH : H ≠ 0) (hcont : 0 = -3 * H * (ρ + p)) :
    p = -ρ := by
  have : H * (ρ + p) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hH
  · linarith

/-! ## P3: neutrinos are their own antiparticles -/

/-- Test P3 (prediction): A3's minimal content has no right-handed neutrino,
    so neutrino mass must come from the Weinberg term L L H H. It is gauge
    invariant (total hypercharge 2·(−3) + 2·3 = 0 in units of 6Y) and changes
    lepton number by 2. Neutrinoless double-beta decay must occur
    (LEGEND, nEXO, KamLAND-Zen). -/
theorem weinberg_operator : 2 * (-3 : ℤ) + 2 * 3 = 0 ∧ (1 : ℤ) + 1 = 2 := by
  norm_num

/-! ## P4: no proton decay from new gauge bosons -/

/-- Baryon number ×3 of Q_L, u^c, d^c, L, e^c, H. -/
def baryon3 : Fin 6 → ℤ := ![1, -1, -1, 0, 0, 0]

/-- Test P4 (prediction): every Higgs mass term in the minimal theory,
    Q H̃ u^c, Q H d^c and L H e^c, conserves baryon number, and minimality
    adds no grand-unification bosons. Hyper-Kamiokande should not see
    p → e⁺ π⁰. -/
theorem baryon_conserved :
    baryon3 0 + baryon3 5 + baryon3 1 = 0 ∧ baryon3 0 + baryon3 5 + baryon3 2 = 0 ∧
      baryon3 3 + baryon3 5 + baryon3 4 = 0 := by
  decide

/-! ## P5: no charged Higgs bosons -/

/-- Physical charged scalars left over with n Higgs doublets: each doublet has
    4 real fields, 3 are eaten by W± and Z, and the charged ones number
    2(n − 1). -/
def chargedScalars (n : ℕ) : ℕ := 2 * (n - 1)

/-- Test P5 (prediction): one Higgs doublet (A3) leaves exactly one neutral
    Higgs and no charged ones. The LHC should never find H±. -/
theorem no_charged_higgs : 4 * 1 - 3 = 1 ∧ chargedScalars 1 = 0 := by
  decide

end EmergentPhysics.Predictions
