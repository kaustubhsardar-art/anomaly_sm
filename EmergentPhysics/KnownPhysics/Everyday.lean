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

/-- Bernoulli's principle, derived from Euler's equation (taken as a
    hypothesis). Along a streamline of a steady, frictionless flow,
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

/-- Arithmetic only: 10⁶⁶ < 10¹¹ · 2²⁰⁰. With `chip_bit_limit` this says
    200 more doublings of today's 10¹¹ transistors would pass the A2 limit for
    1 cm² (see `moore_exceeds_chip_limit`), assuming one bit per transistor.
    It bounds the trend; it does not predict when it stops. -/
theorem moore_must_end : (10 : ℕ) ^ 66 < 10 ^ 11 * 2 ^ 200 := by
  norm_num

/-- Moore's limit from `chip_bit_limit`: the A2 bit limit for 1 cm² is below
    10¹¹ · 2²⁰⁰, so that many transistors (one bit each) cannot fit. -/
theorem moore_exceeds_chip_limit :
    (1 : ℝ) / 10 ^ 4 / (4 * log 2 * (2612 / 10 ^ 73)) < 10 ^ 11 * 2 ^ 200 := by
  have h : ((10 : ℕ) ^ 66 : ℝ) < ((10 ^ 11 * 2 ^ 200 : ℕ) : ℝ) := by exact_mod_cast moore_must_end
  push_cast at h
  linarith [chip_bit_limit]

/-! ## Atomic weights from the nuclear mass formula

An atom with Z protons and N = A − Z neutrons weighs Z·m_H + N·m_n − B/c²,
where B is the nuclear binding energy. The shape of B follows from three
facts: the strong force is short-range and saturates (a volume term ∝ A, less
a surface term ∝ A^(2/3) for nucleons with fewer neighbors), protons repel by
the Coulomb force with the charges derived in `ParticlePhysics` (∝ Z(Z−1)/A^(1/3)),
and the Pauli principle penalizes unequal proton and neutron numbers
(∝ (A − 2Z)²/A), with a pairing term ±a_P/√A. The five coefficients
(15.75, 17.8, 0.711, 23.7, 11.18 MeV) are measured, not derived. -/

/-- The valley of stability. The Z-dependent energy of a nucleus with A
    nucleons is E(Z) = a_C Z(Z−1)/t + a_A(A − 2Z)²/A − D·Z, with t = A^(1/3) and
    D = (m_n − m_H)c². It is lowest at
    Z* = (4a_A + D + a_C/t) / (8a_A/A + 2a_C/t), the most stable proton number. -/
theorem stable_proton_number (aC aA A t D : ℝ) (hA : 0 < A) (ht : 0 < t) (haA : 0 < aA) (haC : 0 < aC)
    (Z : ℝ) :
    let E := fun Z : ℝ => aC * (Z * (Z - 1)) / t + aA * (A - 2 * Z) ^ 2 / A - D * Z
    E ((4 * aA + D + aC / t) / (8 * aA / A + 2 * aC / t)) ≤ E Z := by
  intro E
  set Zs := (4 * aA + D + aC / t) / (8 * aA / A + 2 * aC / t) with hZsdef
  have hden : 0 < 8 * aA / A + 2 * aC / t := by positivity
  have hZ : Zs * (8 * aA / A + 2 * aC / t) = 4 * aA + D + aC / t := div_mul_cancel₀ _ hden.ne'
  have hk : 0 < aC / t + 4 * aA / A := by positivity
  have key : E Z - E Zs = (aC / t + 4 * aA / A) * (Z - Zs) ^ 2 := by
    have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
    simp only [E]
    linear_combination (Z - Zs) * hZ - 4 * aA * (Z - Zs) * hAi
  nlinarith [sq_nonneg (Z - Zs)]

/-- Gold: A = 197, A^(1/3) ≈ 5.8186. The valley of stability sits between 79
    and 80 protons, and gold has 79. -/
theorem gold_valley (t : ℝ) (ht : t ^ 3 = 197) (htp : 0 < t) :
    79 < (4 * (237 / 10) + 782 / 1000 + (711 / 1000) / t) / (8 * (237 / 10) / 197 + 2 * (711 / 1000) / t) ∧
      (4 * (237 / 10) + 782 / 1000 + (711 / 1000) / t) / (8 * (237 / 10) / 197 + 2 * (711 / 1000) / t) < 80 := by
  have lo : (58186 : ℝ) / 10000 < t := by nlinarith [sq_nonneg t, sq_nonneg (t - 58186 / 10000)]
  have hi : t < (58187 : ℝ) / 10000 := by nlinarith [sq_nonneg t, sq_nonneg (t - 58187 / 10000)]
  have hden : 0 < 8 * (237 / 10 : ℝ) / 197 + 2 * (711 / 1000) / t := by positivity
  constructor
  · rw [lt_div_iff₀ hden]; field_simp; nlinarith
  · rw [div_lt_iff₀ hden]; field_simp; nlinarith

/-- Iron-56 (26 protons, 30 neutrons). With t = 56^(1/3) and s = √56, the mass
    formula gives an atomic weight between 55.92 and 55.94 u. The measured value
    is 55.9349 u. -/
theorem iron_atomic_weight (t s : ℝ) (ht : t ^ 3 = 56) (htp : 0 < t) (hs : s ^ 2 = 56) (hsp : 0 < s) :
    let B := 1575 / 100 * 56 - 178 / 10 * t ^ 2 - 711 / 1000 * (26 * 25) / t - 237 / 10 * 16 / 56 + 1118 / 100 / s
    55.92 < (26 * (938783 / 1000) + 30 * (939565 / 1000) - B) / (931494 / 1000) ∧
      (26 * (938783 / 1000) + 30 * (939565 / 1000) - B) / (931494 / 1000) < 55.94 := by
  intro B
  have tlo : (38258 : ℝ) / 10000 < t := by nlinarith [sq_nonneg t, sq_nonneg (t - 38258 / 10000)]
  have thi : t < (38259 : ℝ) / 10000 := by nlinarith [sq_nonneg t, sq_nonneg (t - 38259 / 10000)]
  have slo : (74833 : ℝ) / 10000 < s := by nlinarith
  have shi : s < (74834 : ℝ) / 10000 := by nlinarith
  have r1 : (1 : ℝ) / t < 10000 / 38258 := by rw [div_lt_div_iff₀ htp (by norm_num)]; linarith
  have r2 : (10000 : ℝ) / 38259 < 1 / t := by rw [div_lt_div_iff₀ (by norm_num) htp]; linarith
  have q1 : (1 : ℝ) / s < 10000 / 74833 := by rw [div_lt_div_iff₀ hsp (by norm_num)]; linarith
  have q2 : (10000 : ℝ) / 74834 < 1 / s := by rw [div_lt_div_iff₀ (by norm_num) hsp]; linarith
  have eB : B = 1575 / 100 * 56 - 178 / 10 * t ^ 2 - 711 / 1000 * (26 * 25) * (1 / t) - 237 / 10 * 16 / 56
      + 1118 / 100 * (1 / s) := by simp only [B]; ring
  rw [eB]
  constructor <;> nlinarith

end EmergentPhysics.Everyday
