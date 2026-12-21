module

public import Mathlib

@[expose] public section

/-!
# Bernoulli, Avogadro, atomic weights and the end of Moore's law

Bernoulli's principle is derived from Newton's second law for a fluid. The
Avogadro and atomic-weight results are arithmetic checks against measured
values: since 2019 Avogadro's number is fixed by definition, and atomic
masses depend on nuclear binding, which the theory does not yet predict.
Moore's law is an industry trend, not a law of physics, so it cannot be
proved; what can be proved is that A2 forces it to stop.
-/

namespace EmergentPhysics.Everyday

open Real

/-- Bernoulli's principle. Along a streamline of a steady, frictionless flow,
    Newton's second law for a small parcel of fluid (Euler's equation) is
    ρ v v' = −p' − ρ g h'. Then ½ρv² + p + ρgh is the same at every point. -/
theorem bernoulli (ρ g : ℝ) (v p h v' p' h' : ℝ → ℝ)
    (hv : ∀ x, HasDerivAt v (v' x) x) (hp : ∀ x, HasDerivAt p (p' x) x)
    (hh : ∀ x, HasDerivAt h (h' x) x)
    (euler : ∀ x, ρ * v x * v' x = -p' x - ρ * g * h' x) (x y : ℝ) :
    ρ / 2 * (v x * v x) + p x + ρ * g * h x = ρ / 2 * (v y * v y) + p y + ρ * g * h y := by
  have hF : ∀ z, HasDerivAt (fun z => ρ / 2 * (v z * v z) + p z + ρ * g * h z) 0 z := by
    intro z
    have := ((((hv z).mul (hv z)).const_mul (ρ / 2)).add (hp z)).add ((hh z).const_mul (ρ * g))
    convert this using 1
    linear_combination (-1 : ℝ) * euler z
  exact is_const_of_deriv_eq_zero (fun z => (hF z).differentiableAt) (fun z => (hF z).deriv) x y

/-- Bernoulli, the airplane-wing case: at equal height, where the air moves
    faster the pressure is lower. -/
theorem faster_means_lower_pressure (ρ v₁ v₂ p₁ p₂ : ℝ) (hρ : 0 < ρ)
    (hb : ρ / 2 * v₁ ^ 2 + p₁ = ρ / 2 * v₂ ^ 2 + p₂) (hfast : v₁ ^ 2 < v₂ ^ 2) : p₂ < p₁ := by
  nlinarith

/-- Avogadro's number is the number of atomic mass units in one gram:
    1 g / (1.66053906660 × 10⁻²⁴ g) is 6.0221 × 10²³ to five digits. This is a
    check against the measured atomic mass unit, not a derivation. -/
theorem avogadro_from_amu :
    (60221 : ℝ) * 10 ^ 19 < 1 / (166053906660 / 10 ^ 35) ∧
      1 / (166053906660 / 10 ^ 35) < (60222 : ℝ) * 10 ^ 19 := by
  norm_num

/-- Atomic weights are close to whole numbers because a nucleus is made of
    whole protons and neutrons of nearly 1 u each; binding energy shifts them
    by under 1%. Helium-4 (2 p + 2 n) weighs 4.002602 u. -/
theorem helium_near_whole : |(4002602 : ℝ) / 10 ^ 6 - 4| < 4 / 100 := by
  norm_num [abs_of_pos]

/-- Molar masses add: water, H₂O, is 2 × 1.008 + 15.999 = 18.015 g/mol. -/
theorem water_molar_mass : 2 * (1008 : ℝ) / 1000 + 15999 / 1000 = 18015 / 1000 := by
  norm_num

/-- Why the average atomic weight of chlorine is 35.45 and not a whole number:
    it is a mix of about 75.8% chlorine-35 and 24.2% chlorine-37. -/
theorem chlorine_average :
    |(758 : ℝ) / 1000 * 34969 / 1000 + 242 / 1000 * 36966 / 1000 - 3545 / 100| < 1 / 100 := by
  norm_num [abs_lt]

/-- The A2 storage limit for a 1 cm² chip. A region can hold at most
    area / (4 ln 2 · ℓ_P²) bits, with ℓ_P² = 2.612 × 10⁻⁷⁰ m². For 10⁻⁴ m² that
    is below 10⁶⁶ bits. -/
theorem chip_bit_limit : (1 : ℝ) / 10 ^ 4 / (4 * log 2 * (2612 / 10 ^ 73)) < 10 ^ 66 := by
  have l := log_two_gt_d9
  have hpos : 0 < 4 * log 2 * (2612 / 10 ^ 73 : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- Moore's law must end. A chip today has about 10¹¹ transistors. Doubling
    200 more times would need more than 10⁶⁶ bits on 1 cm², past the A2 limit.
    At one doubling every two years, the trend has at most about 400 years left,
    and in practice far less, since atoms are 10²⁵ times wider than ℓ_P. -/
theorem moore_must_end : (10 : ℕ) ^ 66 < 10 ^ 11 * 2 ^ 200 := by
  norm_num

end EmergentPhysics.Everyday
