module

public import Mathlib

@[expose] public section

/-!
# New predictions: the black-hole frequency comb and the Page time
-/

namespace EmergentPhysics.New

open Real

/-- A Schwarzschild black hole's horizon area A(M) = 16πG²M²/c⁴ grows at
    rate dA/dM = 32πG²M/c⁴. -/
theorem area_rate (G c M : ℝ) :
    HasDerivAt (fun M => 16 * π * G ^ 2 * M ^ 2 / c ^ 4) (32 * π * G ^ 2 * M / c ^ 4) M := by
  have := ((hasDerivAt_pow 2 M).const_mul (16 * π * G ^ 2)).div_const (c ^ 4)
  convert this using 1; ring

/-- P14 (the frequency comb): by A2 the horizon gains or loses area one bit at
    a time, ΔA = 4Għ/c³. The energy of one step, c²ΔA/(dA/dM), is exactly
    ħc³/(8πGM) = kT_Hawking. So black holes emit and ring at evenly spaced
    frequencies ω = n · c³/(8πGM), not a smooth spectrum. -/
theorem one_bit_energy (G c M ħ : ℝ) (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) :
    c ^ 2 * (4 * G * ħ / c ^ 3) / (32 * π * G ^ 2 * M / c ^ 4) = ħ * c ^ 3 / (8 * π * G * M) := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- P14 (size): for a 60-solar-mass remnant like GW150914's, the comb spacing
    f = c³/(16π²GM) lies between 20 and 23 Hz, inside LIGO's band. -/
theorem comb_in_ligo_band :
    (20 : ℝ) < (2998 * 10 ^ 5) ^ 3 / (16 * π ^ 2 * (6674 / 10 ^ 14) * (60 * 1989 * 10 ^ 27)) ∧
      (2998 * 10 ^ 5) ^ 3 / (16 * π ^ 2 * (6674 / 10 ^ 14) * (60 * 1989 * 10 ^ 27)) < (23 : ℝ) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hpos : 0 < 16 * π ^ 2 * (6674 / 10 ^ 14 : ℝ) * (60 * 1989 * 10 ^ 27) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- P15 (the Page time): with finite bits (A2) and unitary evolution, the
    radiation's entanglement peaks when half the bits have left. Bits ∝ M², so
    that is at M = M₀/√2, with 1 − 1/√2 ≈ 29.3% of the mass radiated. -/
theorem page_mass_fraction :
    (1 / sqrt 2) ^ 2 = 1 / 2 ∧ (29 : ℝ) / 100 < 1 - 1 / sqrt 2 ∧ 1 - 1 / sqrt 2 < (30 : ℝ) / 100 := by
  have hs : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpos : 0 < sqrt 2 := by positivity
  have lo : (1414 : ℝ) / 1000 < sqrt 2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hi : sqrt 2 < (1415 : ℝ) / 1000 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by rw [div_pow, hs]; norm_num, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hpos]; nlinarith
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hpos]; nlinarith

/-- P15 (when): the lifetime goes as M³, so what is left after the Page point
    is (1/√2)³ ≈ 35.4% of the lifetime. Information starts coming out
    64.6% of the way through. -/
theorem page_time_fraction :
    (64 : ℝ) / 100 < 1 - (1 / sqrt 2) ^ 3 ∧ 1 - (1 / sqrt 2) ^ 3 < (65 : ℝ) / 100 := by
  have hpos : 0 < sqrt 2 := by positivity
  have hs : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : (1 / sqrt 2) ^ 3 = sqrt 2 / 4 := by
    field_simp
    nlinarith
  have lo : (1414 : ℝ) / 1000 < sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hi : sqrt 2 < (1415 : ℝ) / 1000 := by rw [sqrt_lt' (by norm_num)]; norm_num
  rw [e]
  constructor <;> linarith

end EmergentPhysics.New
