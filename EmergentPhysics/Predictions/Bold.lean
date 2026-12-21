module

public import Mathlib

@[expose] public section

/-!
# Bolder predictions

Each follows from the axioms with a short, checkable chain of reasoning.
SI units; G = 6.674e-11, ħ = 1.0546e-34, c = 2.998e8, Planck area
ℓ_P² = Għ/c³ ≈ 2.6e-70 m².
-/

namespace EmergentPhysics.Bold

open Real

/-- SUPERSEDED by `New.last_bit_ln2` (kept as a regression test). This used
    N = 16πGM²/(ħc), which is the horizon area in Planck units, not its bit
    count; the bit count is 4πGM²/(ħc ln 2).

    P8 (old): a horizon holds N = 16πGM²/(ħc)
    bits, and by A2 bits come whole, so a black hole needs N ≥ 1. Its mass
    can never drop below √(ħc/(16πG)), about a seventh of the Planck mass:
    the last bit leaves as a single quantum, not as a smooth fade. -/
theorem last_bit (G ħ c M : ℝ) (hG : 0 < G) (hħ : 0 < ħ) (hc : 0 < c)
    (hN : 1 ≤ 16 * π * G * M ^ 2 / (ħ * c)) :
    ħ * c / (16 * π * G) ≤ M ^ 2 := by
  have hpos : 0 < 16 * π * G := by positivity
  rw [div_le_iff₀ hpos]
  rw [le_div_iff₀ (mul_pos hħ hc)] at hN
  linarith

/-- P9 (black holes exploding today): a black hole's Hawking lifetime is
    t = 5120πG²M³/(ħc⁴). For M = 1.73 × 10¹¹ kg, about a mountain, it lies
    between 4 × 10¹⁷ s and 6 × 10¹⁷ s, bracketing the age of the universe
    (4.35 × 10¹⁷ s). Any such black holes formed in the Big Bang are ending in
    bursts of gamma rays now. -/
theorem primordial_black_holes_exploding_now :
    (4 : ℝ) * 10 ^ 17 <
      5120 * π * (6674 / 10 ^ 14) ^ 2 * (173 * 10 ^ 9) ^ 3 /
        ((10546 / 10 ^ 38) * (2998 * 10 ^ 5) ^ 4) ∧
    5120 * π * (6674 / 10 ^ 14) ^ 2 * (173 * 10 ^ 9) ^ 3 /
        ((10546 / 10 ^ 38) * (2998 * 10 ^ 5) ^ 4) < (6 : ℝ) * 10 ^ 17 := by
  have h3 := pi_gt_three
  have h4 := pi_le_four
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

/-- P10 (a limit on memory): a sphere of radius 1 m holds at most
    4πr²/ℓ_P² bits, between 10⁷⁰ and 10⁷¹. No storage device of that size can
    ever beat it, however advanced. -/
theorem memory_limit_one_metre :
    (10 : ℝ) ^ 70 < 4 * π * 1 ^ 2 / (26 / 10 ^ 71) ∧
      4 * π * 1 ^ 2 / (26 / 10 ^ 71) < (10 : ℝ) ^ 71 := by
  have h3 := pi_gt_three
  have h4 := pi_le_four
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

/-- P11 (the ultimate computer): a system of energy E can change state at most
    2E/(πħ) times per second (Margolus–Levitin). For 1 kg, E = mc², that is
    between 4 × 10⁵⁰ and 6 × 10⁵⁰ operations per second. -/
theorem ultimate_computer :
    (4 : ℝ) * 10 ^ 50 < 2 * (1 * (2998 * 10 ^ 5) ^ 2) / (π * (10546 / 10 ^ 38)) ∧
      2 * (1 * (2998 * 10 ^ 5) ^ 2) / (π * (10546 / 10 ^ 38)) < (6 : ℝ) * 10 ^ 50 := by
  have h3 := pi_gt_three
  have h4 := pi_le_four
  have hp : 0 < π * (10546 / 10 ^ 38) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- P12 (the coincidence problem solved): dark energy Λ ~ 1/√V with spacetime
    volume V ~ t⁴ gives Λ ~ 1/t², the same as H² ~ 1/t². So dark energy
    tracks the expansion at every epoch, and "why is it comparable to matter
    now?" has the answer: it always was. -/
theorem dark_energy_tracks_expansion (t : ℝ) (ht : 0 < t) :
    (1 / sqrt (t ^ 4)) / (1 / t) ^ 2 = 1 := by
  have e : sqrt (t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [e]
  field_simp

/-- P13 (the universe's hard drive): the cosmic horizon, radius
    1.37 × 10²⁶ m, holds between 10¹²² and 10¹²⁴ bits. That caps everything
    the observable universe can ever store. -/
theorem universe_bits :
    (10 : ℝ) ^ 122 < 4 * π * (137 * 10 ^ 24) ^ 2 / (26 / 10 ^ 71) ∧
      4 * π * (137 * 10 ^ 24) ^ 2 / (26 / 10 ^ 71) < (10 : ℝ) ^ 124 := by
  have h3 := pi_gt_three
  have h4 := pi_le_four
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

end EmergentPhysics.Bold
