module

public import Mathlib

@[expose] public section

/-!
# TDD tests 38–53: Nobel Prize physics with an algebraic core

Each test proves the mathematical heart of a prize-winning result. Purely
experimental prizes have no theorem to check and are not listed.
-/

namespace AnomalySm.Nobel

open Real

/-- Test 38 (GREEN), Planck 1918: E = hν, so doubling frequency doubles energy. -/
theorem planck (h ν : ℝ) : h * (2 * ν) = 2 * (h * ν) := by ring

/-- Test 39 (GREEN), Einstein 1921: photoelectric effect. Below the threshold
    frequency, the would-be kinetic energy hν − φ is negative: no electrons. -/
theorem photoelectric_threshold (h ν φ : ℝ) (hb : h * ν < φ) : h * ν - φ < 0 := by
  linarith

/-- Test 40 (GREEN), Bohr 1922: dropping from level m to a lower level n
    releases positive energy, for E_n = −R / n². -/
theorem bohr_emission (R : ℝ) (n m : ℕ) (hR : 0 < R) (hn : 1 ≤ n) (hnm : n < m) :
    0 < (-R / (m : ℝ) ^ 2) - (-R / (n : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) ^ 2 < (m : ℝ) ^ 2 := by
    have : (n : ℝ) < m := by exact_mod_cast hnm
    nlinarith
  have hinv : 1 / (m : ℝ) ^ 2 < 1 / (n : ℝ) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) hlt
  have e : (-R / (m : ℝ) ^ 2) - (-R / (n : ℝ) ^ 2) = R * (1 / (n : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2) := by
    ring
  rw [e]
  exact mul_pos hR (by linarith)

/-- Test 41 (GREEN), Compton 1927: the wavelength shift k(1 − cos θ) lies in
    [0, 2k]; it is largest for back-scattering. -/
theorem compton_shift (k θ : ℝ) (hk : 0 ≤ k) :
    0 ≤ k * (1 - cos θ) ∧ k * (1 - cos θ) ≤ 2 * k := by
  have := neg_one_le_cos θ
  have := cos_le_one θ
  constructor <;> nlinarith

/-- Test 42 (GREEN), de Broglie 1929: λ = h/p, so doubling momentum halves
    the wavelength. -/
theorem de_broglie (h p : ℝ) : h / (2 * p) = (h / p) / 2 := by
  rw [div_div, mul_comm]

/-- Test 43 (GREEN), Dirac 1933: E² = p² + m² has a negative-energy root too,
    which predicted antimatter. -/
theorem dirac_negative_energy (E p m : ℝ) (h : E ^ 2 = p ^ 2 + m ^ 2) :
    (-E) ^ 2 = p ^ 2 + m ^ 2 := by
  rw [neg_sq]; exact h

/-- Test 44 (GREEN), Feynman–Schwinger–Tomonaga 1965 (QED): sum over paths.
    Two amplitudes add, and the probability gains an interference term. -/
theorem feynman_two_paths (a b : ℂ) :
    Complex.normSq (a + b) =
      Complex.normSq a + Complex.normSq b + 2 * (a * (starRingEnd ℂ) b).re :=
  Complex.normSq_add a b

/-- Test 45 (GREEN), Feynman: opposite-phase paths cancel completely
    (dark fringe). -/
theorem feynman_dark_fringe (a : ℂ) : Complex.normSq (a + -a) = 0 := by
  simp

/-- Test 46 (GREEN), Feynman diagrams: charge is conserved at every vertex.
    e⁻ → e⁻ γ, and e⁻ e⁺ → γ γ. -/
theorem feynman_vertex_charge :
    (-1 : ℤ) = -1 + 0 ∧ (-1 : ℤ) + 1 = 0 + 0 := by norm_num

/-- Test 47 (GREEN), Glashow–Salam–Weinberg 1979: with m_W = m_Z cos θ_W, the
    ρ parameter m_W² / (m_Z² cos² θ_W) equals 1. -/
theorem electroweak_rho (mZ θ : ℝ) (hZ : mZ ≠ 0) (hc : cos θ ≠ 0) :
    (mZ * cos θ) ^ 2 / (mZ ^ 2 * cos θ ^ 2) = 1 := by
  field_simp

/-- Test 48 (GREEN), Gross–Politzer–Wilczek 2004: asymptotic freedom.
    The QCD coefficient β₀ = 11 − 2n_f/3 is positive for the 6 known quarks,
    and would turn negative with 17 flavors. -/
theorem asymptotic_freedom :
    (0 : ℚ) < 11 - 2 * 6 / 3 ∧ (11 : ℚ) - 2 * 17 / 3 < 0 := by norm_num

/-- Test 49 (GREEN), Englert–Higgs 2013: the Mexican-hat potential
    V = −μ²φ² + λφ⁴ is flat at φ² = μ² / (2λ), the Higgs vacuum. -/
theorem higgs_vacuum (μ lam φ : ℝ) (hl : lam ≠ 0) (h : φ ^ 2 = μ ^ 2 / (2 * lam)) :
    -2 * μ ^ 2 * φ + 4 * lam * φ ^ 3 = 0 := by
  have e : φ ^ 3 = φ * φ ^ 2 := by ring
  rw [e, h]
  field_simp
  ring

/-- Test 50 (GREEN), Kajita–McDonald 2015: neutrino oscillation probability
    sin²(2θ) sin²(x) is a valid probability. -/
theorem neutrino_oscillation (θ x : ℝ) :
    0 ≤ sin (2 * θ) ^ 2 * sin x ^ 2 ∧ sin (2 * θ) ^ 2 * sin x ^ 2 ≤ 1 := by
  have a := sin_sq_le_one (2 * θ)
  have b := sin_sq_le_one x
  constructor
  · positivity
  · nlinarith [sq_nonneg (sin (2 * θ)), sq_nonneg (sin x)]

/-- Test 51 (GREEN), Weiss–Barish–Thorne 2017 (LIGO) with Hawking's area
    theorem: horizon area (∝ M²) cannot shrink, so when two equal black holes
    of mass M merge (M_f² ≥ 2M²), at most (2 − √2)M, about 29%, can be
    radiated as gravitational waves. -/
theorem hawking_radiation_bound (M Mf : ℝ) (hMf : 0 ≤ Mf) (hM : 0 ≤ M)
    (harea : 2 * M ^ 2 ≤ Mf ^ 2) :
    2 * M - Mf ≤ (2 - sqrt 2) * M := by
  have h1 : sqrt (2 * M ^ 2) ≤ sqrt (Mf ^ 2) := sqrt_le_sqrt harea
  rw [sqrt_mul (by norm_num), sqrt_sq hM, sqrt_sq hMf] at h1
  linarith

/-- Test 52 (GREEN), Aspect–Clauser–Zeilinger 2022: any local hidden-variable
    model obeys the CHSH bound |S| ≤ 2. -/
theorem chsh_local (a a' b b' : ℤ)
    (ha : a = 1 ∨ a = -1) (ha' : a' = 1 ∨ a' = -1)
    (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num

/-- Test 53 (GREEN), Aspect–Clauser–Zeilinger 2022: quantum mechanics reaches
    2√2, which breaks the local bound. Nature agrees with quantum mechanics. -/
theorem chsh_quantum_violates : (2 : ℝ) < 2 * sqrt 2 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

end AnomalySm.Nobel
