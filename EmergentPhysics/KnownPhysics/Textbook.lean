module

public import Mathlib

@[expose] public section

/-!
# TDD tests 25–28: more textbook physics

Units: c = 1.
-/

namespace EmergentPhysics.More

/-- Test 25 (GREEN): mass–energy relation. With E = γm and p = γmv,
    E² − p² = m², so a particle at rest has E = m (E = mc²). -/
theorem energy_momentum (m v γ : ℝ) (h : γ^2 * (1 - v^2) = 1) :
    (γ * m)^2 - (γ * m * v)^2 = m^2 := by
  have e : (γ * m)^2 - (γ * m * v)^2 = γ^2 * (1 - v^2) * m^2 := by ring
  rw [e, h, one_mul]

/-- Test 26 (GREEN): harmonic oscillator energy is constant in time.
    x = A cos ωt, v = −Aω sin ωt. -/
theorem oscillator_energy (A ω t : ℝ) :
    (1/2) * (-A * ω * Real.sin (ω * t))^2 + (1/2) * ω^2 * (A * Real.cos (ω * t))^2
      = (1/2) * A^2 * ω^2 := by
  have := Real.sin_sq_add_cos_sq (ω * t)
  linear_combination (1/2) * A^2 * ω^2 * this

/-- Test 27 (GREEN): elastic collision of equal masses. Conservation of
    momentum and kinetic energy alone force the bodies either to pass through
    unchanged or to swap velocities. -/
theorem equal_mass_collision (u1 u2 w1 w2 : ℝ)
    (hp : w1 + w2 = u1 + u2) (hE : w1 ^ 2 + w2 ^ 2 = u1 ^ 2 + u2 ^ 2) :
    (w1 = u1 ∧ w2 = u2) ∨ (w1 = u2 ∧ w2 = u1) := by
  have h2 : w2 = u1 + u2 - w1 := by linarith
  subst h2
  have key : (w1 - u1) * (w1 - u2) = 0 := by nlinarith
  rcases mul_eq_zero.mp key with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Test 28 (GREEN): Kirchhoff's voltage law for a single loop. A battery V
    driving current I = V / (R1 + R2) through two resistors: the voltage drops
    sum to V. -/
theorem kirchhoff_voltage (V R1 R2 : ℝ) (h : R1 + R2 ≠ 0) :
    (V / (R1 + R2)) * R1 + (V / (R1 + R2)) * R2 = V := by
  field_simp

/-- Test 0 (GREEN): 1 + 1 = 2 for natural numbers. Lean's ℕ is built from
    zero and successor (Peano), and both sides compute to `succ (succ zero)`,
    so the proof is `rfl`. Whitehead and Russell needed hundreds of pages in
    Principia Mathematica to reach this. -/
theorem one_plus_one : (1 : ℕ) + 1 = 2 := rfl

/-- Test 0b (GREEN): 1 + 1 = 2 also holds in the real numbers. -/
theorem one_plus_one_real : (1 : ℝ) + 1 = 2 := by norm_num

end EmergentPhysics.More
