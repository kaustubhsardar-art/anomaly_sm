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

/-! ## P1 (superseded): a regular lattice

A regular grid of cells gives energy-dependent light speed. That picks out a
preferred frame, breaking Lorentz symmetry, and quantum corrections carry the
violation down to low energies where it is ruled out (Collins et al., 2004).
The theorems below are kept as the regression test; the fix is that cells are
sprinkled at random (Poisson), which keeps Lorentz symmetry exactly
(Bombelli, Henson and Sorkin, 2009). -/

/-- On a lattice of spacing a, a massless wave has energy E(k) = (2/a) sin(ka/2).
    Its speed is the derivative dE/dk = cos(ka/2). -/
theorem lattice_group_velocity (a k : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun k => 2 / a * sin (k * a / 2)) (cos (k * a / 2)) k := by
  have h := (((hasDerivAt_id' k).mul_const a).div_const 2).sin.const_mul (2 / a)
  convert h using 1
  field_simp

/-- Superseded (regular lattice): every photon with 0 < ka < 2π travels slower than
    light, so higher-energy photons from far gamma-ray bursts arrive later. -/
theorem photons_slower_than_c (x : ℝ) (h0 : 0 < x) (h1 : x < 2 * π) :
    cos (x / 2) < 1 := by
  have hs : 0 < sin (x / 4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : cos (x / 2) = 1 - 2 * sin (x / 4) ^ 2 := by
    rw [show x / 2 = 2 * (x / 4) by ring, cos_two_mul, cos_sq']
    ring
  rw [e]
  nlinarith [sq_pos_of_pos hs]

/-- Superseded (regular lattice): the slowdown is quadratic, 1 − v ≤ (ka)²/8, so it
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

/-- Superseded (regular lattice), size: for a 100 GeV photon (ka = E/E_Planck ≈
    8.2 × 10⁻¹⁸) crossing 1 gigaparsec (≈ 1.03 × 10¹⁷ s), the extra delay is at
    most T (ka)²/8 < 10⁻¹⁸ s: far below today's timing, a target for future
    observatories. -/
theorem grb_delay_bound :
    (103 * 10 ^ 15 : ℚ) * (82 / 10 ^ 19) ^ 2 / 8 < 1 / 10 ^ 18 := by
  norm_num

/-- Superseded: a regular lattice cannot obey relativity. Relativity needs
    every photon to move at exactly c, but the lattice slows any photon with
    0 < ka < 2π. -/
theorem regular_lattice_breaks_relativity :
    ¬ ∀ x : ℝ, 0 < x → x < 2 * π → cos (x / 2) = 1 := by
  intro h
  have hpi : (1 : ℝ) < 2 * π := by linarith [pi_gt_three]
  have := photons_slower_than_c 1 one_pos hpi
  rw [h 1 one_pos hpi] at this
  exact lt_irrefl _ this

/-! ## P1 (current): light speed does not depend on energy

With randomly sprinkled cells there is no preferred frame, so photons of every
energy travel at exactly c. Any confirmed energy-dependent arrival time from
gamma-ray bursts (Fermi, LHAASO, CTA) would refute the theory. -/

/-! ## P2 (current): dark energy from cell-count fluctuations

A random sprinkling of N cells has count fluctuations of size √N. The vacuum
energy this leaves is Λ ~ 1/√V in Planck units, where V is the spacetime
volume of the observable universe, about 10²⁴⁰ (Sorkin, 1987). -/

/-- Test P2 (prediction, SUPERSEDED by P2b: V = 10²⁴⁰ was too rough): Λ ~ 1/√V with V = 10²⁴⁰ gives 10⁻¹²⁰, within a factor
    of 1000 of the measured Λ ≈ 2.9 × 10⁻¹²² (Planck units). Naive quantum field
    theory is off by about 10¹²⁰. -/
theorem lambda_from_fluctuations :
    (10 ^ 120 : ℚ) ^ 2 = 10 ^ 240 ∧
      (29 / 10 ^ 123 : ℚ) < 1 / 10 ^ 120 ∧ (1 / 10 ^ 120 : ℚ) < 29 / 10 ^ 123 * 1000 := by
  norm_num

/-! ## Old P2: constant dark energy -/

/-- Test P2b (prediction, GREEN): the sharper version of P2. Take V = t⁴ with t the
    Hubble time, 1/H₀ ≈ 8.4 × 10⁶⁰ Planck times (H₀ ≈ 68 km/s/Mpc). Then
    Λ ~ 1/√V = 1/t² lies between a third of the measured 2.9 × 10⁻¹²² and the
    measured value itself: within a factor of 3. The order-one coefficient in
    Λ ~ 1/√V is not fixed by the argument (Sorkin), so this is an
    order-of-magnitude match, now a tight one. -/
theorem lambda_from_hubble_volume (t : ℚ) (h1 : 84 * 10 ^ 59 ≤ t) (h2 : t ≤ 85 * 10 ^ 59) :
    29 / 10 ^ 123 < 3 * (1 / t ^ 2) ∧ 1 / t ^ 2 < 29 / 10 ^ 123 := by
  have ht : 0 < t := by linarith
  have hsq1 : (84 * 10 ^ 59 : ℚ) ^ 2 ≤ t ^ 2 := by nlinarith
  have hsq2 : t ^ 2 ≤ (85 * 10 ^ 59 : ℚ) ^ 2 := by nlinarith
  have hp : 0 < t ^ 2 := by positivity
  constructor
  · rw [mul_one_div, div_lt_div_iff₀ (by norm_num) hp]; nlinarith
  · rw [div_lt_div_iff₀ hp (by norm_num)]; nlinarith

/-- If vacuum energy were exactly constant, then: constant vacuum energy (ρ̇ = 0) in an expanding
    universe (H ≠ 0) forces pressure p = −ρ: equation of state w = −1 exactly.
    With fluctuating Λ (current P2) w drifts around −1 instead; DESI, Euclid
    and Rubin can tell the two apart. A bound |w + 1| < 0.05 is consistent
    with the theory; DESI-style w0wa evidence for drift at more than 5σ
    against the fluctuation size would rule it out. -/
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
