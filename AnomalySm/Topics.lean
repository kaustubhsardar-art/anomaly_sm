module

public import Mathlib

@[expose] public section

/-!
# TDD tests 29–37: topics from PhysLean's module tree

Topic list taken from github.com/HEPLean/PhysLean (`Physlib/`); proofs are ours.
-/

namespace AnomalySm.Topics

open Real

/-- Test 29 (GREEN), Optics: crossed polarizers block all light
    (Malus: I = I₀ cos²θ at θ = π/2). -/
theorem malus_crossed (I0 : ℝ) : I0 * cos (π / 2) ^ 2 = 0 := by
  simp [cos_pi_div_two]

/-- Test 30 (GREEN), Optics: Malus intensity never exceeds the input. -/
theorem malus_bound (I0 θ : ℝ) (h : 0 ≤ I0) : I0 * cos θ ^ 2 ≤ I0 := by
  have h1 : cos θ ^ 2 ≤ 1 := by nlinarith [cos_sq_le_one θ]
  nlinarith

/-- Test 31 (GREEN), Orbital mechanics: Kepler's third law for a circular
    orbit. Gravity supplies the centripetal force (v² = GM/r) and T = 2πr/v,
    so T² = 4π² r³ / (GM). -/
theorem kepler_third (G M r v : ℝ) (hr : r ≠ 0) (_hv : v ≠ 0) (_hGM : G * M ≠ 0)
    (hcirc : v ^ 2 = G * M / r) :
    (2 * π * r / v) ^ 2 = 4 * π ^ 2 * r ^ 3 / (G * M) := by
  rw [div_pow, hcirc]
  field_simp
  ring

/-- Test 32 (GREEN), Damped oscillator: one damping step never speeds the
    body up (v' = v − γ v dt, 0 ≤ γ dt ≤ 1). -/
theorem damping_slows (v k : ℝ) (h0 : 0 ≤ k) (h1 : k ≤ 1) :
    |v - k * v| ≤ |v| := by
  have : v - k * v = (1 - k) * v := by ring
  rw [this, abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg v]

/-- Test 33 (GREEN), Pendulum: the small-angle period 2π√(L/g) does not
    depend on the mass. -/
theorem pendulum_mass_free (L g m₁ m₂ : ℝ) :
    (fun (_ : ℝ) => 2 * π * sqrt (L / g)) m₁ = (fun (_ : ℝ) => 2 * π * sqrt (L / g)) m₂ :=
  rfl

/-- Test 34 (GREEN), Tight-binding chain: band energy E(k) = −2t cos k lies
    in [−2t, 2t]. -/
theorem band_width (t k : ℝ) (ht : 0 ≤ t) :
    -2 * t ≤ -2 * t * cos k ∧ -2 * t * cos k ≤ 2 * t := by
  have := neg_one_le_cos k
  have := cos_le_one k
  constructor <;> nlinarith

/-- Test 35 (GREEN), Cosmology (FLRW): Hubble's law v = H d looks the same
    from every galaxy. Relative velocities obey the same law. -/
theorem hubble_homogeneous (H d1 d2 : ℝ) : H * d1 - H * d2 = H * (d1 - d2) := by
  ring

/-- Test 36 (GREEN), Wave equation: a linear profile f(x − t) moves right at
    speed 1. One step forward in x changes it by minus one step forward in t. -/
theorem wave_travels (a b x t : ℝ) :
    (a * ((x + 1) - t) + b) - (a * (x - t) + b) =
      -((a * (x - (t + 1)) + b) - (a * (x - t) + b)) := by
  ring

/-- Test 37 (GREEN), Probability: a fair split of probability p between two
    outcomes still sums to p. -/
theorem probability_split (p q : ℝ) : q * p + (1 - q) * p = p := by
  ring

end AnomalySm.Topics
