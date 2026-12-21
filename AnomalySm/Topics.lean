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

/-- Test 33a (GREEN), Pendulum (small-angle, sin θ ≈ θ): θ(t) = A cos(ωt)
    with ω = √(g/L) solves m L θ'' = −m g θ for every mass m. -/
theorem pendulum_solves (A m L g t : ℝ) (hL : 0 < L) (hg : 0 < g) :
    let ω := sqrt (g / L)
    HasDerivAt (fun t => A * cos (ω * t)) (-A * ω * sin (ω * t)) t ∧
    HasDerivAt (fun t => -A * ω * sin (ω * t)) (-A * ω ^ 2 * cos (ω * t)) t ∧
    m * L * (-A * ω ^ 2 * cos (ω * t)) = -m * g * (A * cos (ω * t)) := by
  intro ω
  refine ⟨?_, ?_, ?_⟩
  · have := (((hasDerivAt_id' t).const_mul ω).cos).const_mul A
    convert this using 1; ring
  · have := (((hasDerivAt_id' t).const_mul ω).sin).const_mul (-A * ω)
    convert this using 1; ring
  · have hω : ω ^ 2 = g / L := sq_sqrt (div_nonneg hg.le hL.le)
    rw [hω]; field_simp

/-- Test 33b (GREEN), Pendulum: the motion repeats after T = 2π√(L/g). The
    period comes out of the equation of motion and contains no mass. -/
theorem pendulum_period (A L g t : ℝ) (hL : 0 < L) (hg : 0 < g) :
    A * cos (sqrt (g / L) * (t + 2 * π * sqrt (L / g))) = A * cos (sqrt (g / L) * t) := by
  have hpos : 0 < sqrt (g / L) := sqrt_pos.mpr (div_pos hg hL)
  have hinv : sqrt (L / g) = (sqrt (g / L))⁻¹ := by
    rw [← sqrt_inv, inv_div]
  have e : sqrt (g / L) * (t + 2 * π * sqrt (L / g)) = sqrt (g / L) * t + 2 * π := by
    rw [hinv]; field_simp
  rw [e, cos_add_two_pi]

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

/-- Test 36 (GREEN), Wave equation (d'Alembert): for any twice-differentiable
    profile f, u(x, t) = f(x − t) has u_x = f'(x − t), u_t = −f'(x − t), and
    u_xx = u_tt = f''(x − t). So u_tt = u_xx: the shape travels at speed 1. -/
theorem wave_dalembert (f f1 f2 : ℝ → ℝ)
    (hf : ∀ y, HasDerivAt f (f1 y) y) (hf1 : ∀ y, HasDerivAt f1 (f2 y) y) (x t : ℝ) :
    HasDerivAt (fun x => f (x - t)) (f1 (x - t)) x ∧
    HasDerivAt (fun x => f1 (x - t)) (f2 (x - t)) x ∧
    HasDerivAt (fun t => f (x - t)) (-f1 (x - t)) t ∧
    HasDerivAt (fun t => -f1 (x - t)) (f2 (x - t)) t := by
  have dx : HasDerivAt (fun x : ℝ => x - t) 1 x := (hasDerivAt_id' x).sub_const t
  have dt : HasDerivAt (fun t : ℝ => x - t) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub x
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hf (x - t)).comp x dx).congr_deriv (by ring)
  · exact ((hf1 (x - t)).comp x dx).congr_deriv (by ring)
  · exact ((hf (x - t)).comp t dt).congr_deriv (by ring)
  · exact (((hf1 (x - t)).comp t dt).neg).congr_deriv (by ring)

/-- Test 37 (GREEN), Probability: a fair split of probability p between two
    outcomes still sums to p. -/
theorem probability_split (p q : ℝ) : q * p + (1 - q) * p = p := by
  ring

end AnomalySm.Topics
