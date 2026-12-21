module

public import Mathlib

@[expose] public section

/-!
# TDD tests 8–11: relativity, Newton, electricity, weak decay

Units: c = 1.
-/

namespace AnomalySm.Classical

/-! ## Special relativity -/

/-- Test 8a (GREEN): a boost preserves the interval t² − x². -/
theorem interval_invariant (t x v γ : ℝ) (h : γ^2 * (1 - v^2) = 1) :
    (γ * (t - v * x))^2 - (γ * (x - v * t))^2 = t^2 - x^2 := by
  have e : (γ * (t - v * x))^2 - (γ * (x - v * t))^2
      = γ^2 * (1 - v^2) * (t^2 - x^2) := by ring
  rw [e, h, one_mul]

/-- Test 8b (GREEN): adding two sub-light speeds stays below light speed. -/
theorem velocity_addition_subluminal (u v : ℝ) (hu : |u| < 1) (hv : |v| < 1) :
    |(u + v) / (1 + u * v)| < 1 := by
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  obtain ⟨hv1, hv2⟩ := abs_lt.mp hv
  have hpos : 0 < 1 + u * v := by nlinarith [mul_pos (by linarith : (0:ℝ) < 1 + u) (by linarith : (0:ℝ) < 1 - v), mul_pos (by linarith : (0:ℝ) < 1 - u) (by linarith : (0:ℝ) < 1 + v)]
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  refine abs_lt.mpr ⟨?_, ?_⟩
  · nlinarith [mul_pos (by linarith : (0:ℝ) < 1 + u) (by linarith : (0:ℝ) < 1 + v)]
  · nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - u) (by linarith : (0:ℝ) < 1 - v)]

/-- Test 8c (GREEN): light speed is invariant, 1 ⊕ v = 1. -/
theorem light_speed_invariant (v : ℝ) (hv : 1 + v ≠ 0) :
    (1 + v) / (1 + 1 * v) = 1 := by
  rw [one_mul]; exact div_self hv

/-! ## Newton -/

/-- Test 9a (GREEN): third law ⇒ total momentum conserved in one step. -/
theorem momentum_conserved (p1 p2 F dt : ℝ) :
    (p1 + F * dt) + (p2 + (-F) * dt) = p1 + p2 := by ring

/-- Velocity after n steps under constant force (Euler update). -/
def vel (v0 a dt : ℝ) : ℕ → ℝ
  | 0     => v0
  | n + 1 => vel v0 a dt n + a * dt

/-- Test 9b (GREEN): second law with constant force ⇒ v = v₀ + a·t. -/
theorem constant_force (v0 a dt : ℝ) (n : ℕ) :
    vel v0 a dt n = v0 + a * (n * dt) := by
  induction n with
  | zero => simp [vel]
  | succ n ih => simp only [vel, ih]; push_cast; ring

/-! ## Electricity -/

/-- Coulomb force on charge 1 from charge 2 in 1D. -/
noncomputable def coulomb (k q1 q2 x1 x2 : ℝ) : ℝ :=
  k * q1 * q2 * (x1 - x2) / |x1 - x2|^3

/-- Test 10a (GREEN): Coulomb forces are equal and opposite. -/
theorem coulomb_third_law (k q1 q2 x1 x2 : ℝ) :
    coulomb k q1 q2 x1 x2 = - coulomb k q2 q1 x2 x1 := by
  unfold coulomb
  rw [abs_sub_comm x2 x1]
  ring

/-- Test 10b (GREEN): parallel resistors, I₁ + I₂ = V / R_eq. -/
theorem parallel_resistors (V R1 R2 : ℝ) (h1 : R1 ≠ 0) (h2 : R2 ≠ 0)
    (_h12 : R1 + R2 ≠ 0) :
    V / R1 + V / R2 = V / (R1 * R2 / (R1 + R2)) := by
  field_simp
  ring

/-- Test 10c (GREEN): series resistors, same current through both. -/
theorem series_resistors (I R1 R2 : ℝ) :
    I * R1 + I * R2 = I * (R1 + R2) := by ring

/-! ## Weak interaction

Electric charge Q = T₃ + Y, with the hypercharges derived in
`Hypercharge.v2_charges_unique` normalized by Y(Q_L) = 1/6. -/

def Y_QL : ℚ := 1/6
def Y_L  : ℚ := -3 * Y_QL         -- from v2: l = -3q

def Q_up       : ℚ :=  1/2 + Y_QL
def Q_down     : ℚ := -1/2 + Y_QL
def Q_neutrino : ℚ :=  1/2 + Y_L
def Q_electron : ℚ := -1/2 + Y_L
def Q_W        : ℚ := Q_down - Q_up   -- charge carried by the W in d → u W

/-- Test 11a (GREEN): derived charges match observation. -/
theorem charges :
    Q_up = 2/3 ∧ Q_down = -1/3 ∧ Q_electron = -1 ∧ Q_neutrino = 0 ∧ Q_W = -1 := by
  norm_num [Q_up, Q_down, Q_electron, Q_neutrino, Q_W, Y_L, Y_QL]

/-- Test 11b (GREEN): beta decay d → u e⁻ ν̄ conserves charge. -/
theorem beta_decay_charge :
    Q_down = Q_up + Q_electron + (-Q_neutrino) := by
  norm_num [Q_up, Q_down, Q_electron, Q_neutrino, Y_L, Y_QL]

/-- Test 11c (GREEN): beta decay conserves lepton number (e⁻: +1, ν̄: −1). -/
theorem beta_decay_lepton : (0 : ℤ) = 1 + (-1) := by norm_num

/-- Test 11d (GREEN): N(t) = N₀ e^{−kt} solves dN/dt = −kN. -/
theorem decay_law (N0 k t : ℝ) :
    HasDerivAt (fun t => N0 * Real.exp (-k * t))
      (-k * (N0 * Real.exp (-k * t))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-k)).exp).const_mul N0
  convert h using 1
  ring

/-- Test 11e (GREEN): after one half-life, half the nuclei remain. -/
theorem half_life (N0 k : ℝ) (hk : k ≠ 0) :
    N0 * Real.exp (-k * (Real.log 2 / k)) = N0 / 2 := by
  have : -k * (Real.log 2 / k) = -Real.log 2 := by field_simp
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
  ring

end AnomalySm.Classical
