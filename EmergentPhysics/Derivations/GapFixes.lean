module

public import Mathlib

@[expose] public section

/-!
# Five rounds of closing open gaps
-/

namespace EmergentPhysics.GapFixes

open Real Filter Topology

/-- Round 1 (rule 9, general continuum limit): for *any* function with a
    derivative at x, the lattice difference (f(x + h) − f(x))/h tends to f'(x)
    as the spacing h shrinks. Before, this was only checked on polynomials. -/
theorem continuum_limit (f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x) :
    Tendsto (fun t => t⁻¹ • (f (x + t) - f x)) (𝓝[≠] 0) (𝓝 f') :=
  hasDerivAt_iff_tendsto_slope_zero.mp h

/-- Round 2 (random sprinkling is frame independent): a Lorentz boost
    [[γ, −γv], [−γv, γ]] has determinant γ²(1 − v²) = 1, so it preserves
    spacetime volume. A Poisson sprinkling's expected number of cells in a
    region is its volume, so every observer sees the same density. -/
theorem boost_preserves_volume (v γ : ℝ) (h : γ ^ 2 * (1 - v ^ 2) = 1) :
    γ * γ - (-γ * v) * (-γ * v) = 1 := by
  linear_combination h

/-- Round 3 (gauge forces from the cell algebra, assumed as A4): the unitary symmetries of
    ℂ ⊕ ℍ ⊕ M₃(ℂ) have 1 + 3 + 9 generators; unimodularity removes 1. That
    leaves 12 force carriers, exactly the 8 gluons, W⁺, W⁻, Z and the photon. -/
theorem force_carriers_count : (1 + 3 + 3 ^ 2) - 1 = 8 + 3 + 1 := by norm_num

/-- SUPERSEDED (v14). Round 4 (black holes): this counts one unit per Planck
    area, N = 4πr²c³/(Għ), which contradicts N1 and N2 (one bit per 4 ln 2
    Planck areas). The algebra is right but the bit density is not the one the
    theory uses. Replaced by `hawking_temperature_bits`. Original text: a black
    hole of mass M has horizon r = 2GM/c², whose surface holds
    N = 4πr²c³/(Għ) bits (A2). Sharing its energy Mc² by equipartition
    (Mc² = ½NkT) gives T = ħc³/(8πGMk), Hawking's formula. -/
theorem hawking_temperature (G M c ħ k : ℝ) (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0)
    (hħ : ħ ≠ 0) (hk : k ≠ 0) :
    let r := 2 * G * M / c ^ 2
    let N := 4 * π * r ^ 2 * c ^ 3 / (G * ħ)
    2 * (M * c ^ 2) / (N * k) = ħ * c ^ 3 / (8 * π * G * M * k) := by
  intro r N
  have hπ : π ≠ 0 := pi_ne_zero
  simp only [r, N]
  field_simp
  ring

/-- R4b (Rules + physics, replaces R4). Assumption H: each horizon cell holds
    one full bit (A2 saturated) and a bit takes 4 ln 2 Planck areas, so
    N = A c³/(4 ln 2 · Għ) and S = k ln 2 · N = kA c³/(4Għ), the
    Bekenstein-Hawking entropy. S is proportional to M², so dS/dM = 2S/M, and
    the first law c² dM = T dS gives T = c²/(dS/dM) = ħc³/(8πGMk). -/
theorem hawking_temperature_bits (G M c ħ k : ℝ) (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0)
    (hħ : ħ ≠ 0) (hk : k ≠ 0) :
    let r := 2 * G * M / c ^ 2
    let N := 4 * π * r ^ 2 * c ^ 3 / (4 * log 2 * G * ħ)
    let S := k * log 2 * N
    c ^ 2 / (2 * S / M) = ħ * c ^ 3 / (8 * π * G * M * k) := by
  intro r N S
  have hπ : π ≠ 0 := pi_ne_zero
  have hl : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  simp only [S, N, r]
  field_simp
  ring

/-- SUPERSEDED as the gravity route by test 123 (Jacobson). Round 5 (consistent with entropic gravity): Verlinde's entropy step
    ΔS/Δx = 2πkmc/ħ is a stated hypothesis here, not derived. Taking it as
    given, Newton's F = ma forces the temperature seen by an accelerated
    observer to be T = ħa/(2πck), the Unruh effect. So the step is consistent
    with known physics; it is not fixed by the axioms. -/
theorem unruh_from_entropy_step (m a T k c ħ : ℝ) (hm : m ≠ 0) (hk : k ≠ 0)
    (hc : c ≠ 0) (hħ : ħ ≠ 0) (hF : m * a = T * (2 * π * k * m * c / ħ)) :
    T = ħ * a / (2 * π * c * k) := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hden : 2 * π * c * k ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hc) hk
  rw [eq_div_iff hden]
  field_simp at hF
  linear_combination -hF

end EmergentPhysics.GapFixes
