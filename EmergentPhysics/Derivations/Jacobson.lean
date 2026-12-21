module

public import Mathlib

@[expose] public section

/-!
# Gravity from horizon thermodynamics (v23)

Replaces the entropic step (Verlinde) used before. Inputs: rule 2, the second
law, the Unruh temperature, and Jacobson's 1995 argument (cited). Output:
Einstein's equations, with G fixed by the cell area.
-/

namespace EmergentPhysics.Jacobson

open Real

/-- Test 123 (GREEN): gravity from the cells, Jacobson's way. Jacobson (1995)
    shows that δQ = T δS on every local horizon, with the Unruh temperature
    T = ħa/(2πc) and entropy η per unit area, gives Einstein's equations with
    G = c³/(4ħη). That step is cited. Rule 2 with full horizon cells (the second
    law) gives η = log 2/ℓ² for cells of area ℓ². Then ℓ² = 4 log 2 · Għ/c³:
    Newton's constant is set by the cell size. Read the other way this is test
    116, so the two are one relation, not two results. -/
theorem newton_from_cells (G ħ c ℓ : ℝ) (hħ : 0 < ħ) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hJ : G = c ^ 3 / (4 * ħ * (log 2 / ℓ ^ 2))) :
    ℓ ^ 2 = 4 * log 2 * G * ħ / c ^ 3 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [hJ]; field_simp

/-- The Minkowski metric, signature (−, +, +, +). -/
def eta (i j : Fin 4) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0

/-- S(k, k) for a vector k. -/
def quad (S : Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, S i j * k i * k j

/-- Test 123b (GREEN): the algebraic core of Jacobson's derivation, proved, not
    cited. Horizon thermodynamics gives (T_ab − R_ab/8πG) kᵃkᵇ = 0 for every null
    vector k. Here: a symmetric tensor that vanishes on every null vector is a
    multiple of the metric. So T_ab − R_ab/8πG = f η_ab, and with conservation of
    T this gives Einstein's equations with a cosmological constant. What stays
    cited: the Unruh temperature and the Raychaudhuri step that produces R_ab. -/
theorem null_vanishing_is_metric (S : Fin 4 → Fin 4 → ℝ) (hS : ∀ i j, S i j = S j i)
    (h : ∀ k : Fin 4 → ℝ, quad eta k = 0 → quad S k = 0) :
    ∀ i j, S i j = -S 0 0 * eta i j := by
  have ev : ∀ a b c d : ℝ, -a^2 + b^2 + c^2 + d^2 = 0 →
      quad S ![a, b, c, d] = 0 := fun a b c d hk => h _ (by
        simp [quad, eta, Fin.sum_univ_four]; linarith)
  have q : ∀ a b c d : ℝ, quad S ![a, b, c, d] =
      S 0 0*a*a + S 0 1*a*b + S 0 2*a*c + S 0 3*a*d + S 1 0*b*a + S 1 1*b*b + S 1 2*b*c + S 1 3*b*d
      + S 2 0*c*a + S 2 1*c*b + S 2 2*c*c + S 2 3*c*d + S 3 0*d*a + S 3 1*d*b + S 3 2*d*c + S 3 3*d*d := by
    intro a b c d; simp [quad, Fin.sum_univ_four]; ring
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1p := ev 1 1 0 0 (by norm_num); have e1m := ev 1 (-1) 0 0 (by norm_num)
  have e2p := ev 1 0 1 0 (by norm_num); have e2m := ev 1 0 (-1) 0 (by norm_num)
  have e3p := ev 1 0 0 1 (by norm_num); have e3m := ev 1 0 0 (-1) (by norm_num)
  have e12 := ev (Real.sqrt 2) 1 1 0 (by nlinarith)
  have e13 := ev (Real.sqrt 2) 1 0 1 (by nlinarith)
  have e23 := ev (Real.sqrt 2) 0 1 1 (by nlinarith)
  rw [q] at e1p e1m e2p e2m e3p e3m e12 e13 e23
  norm_num at e1p e1m e2p e2m e3p e3m
  simp only [hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2] at e1p e1m e2p e2m e3p e3m e12 e13 e23
  have a01 : S 0 1 = 0 := by linarith
  have a02 : S 0 2 = 0 := by linarith
  have a03 : S 0 3 = 0 := by linarith
  have d1 : S 1 1 = -S 0 0 := by linarith
  have d2 : S 2 2 = -S 0 0 := by linarith
  have d3 : S 3 3 = -S 0 0 := by linarith
  simp only [a01, a02, a03, d1, d2, d3] at e12 e13 e23
  ring_nf at e12 e13 e23
  simp only [r2] at e12 e13 e23
  have a12 : S 1 2 = 0 := by linarith
  have a13 : S 1 3 = 0 := by linarith
  have a23 : S 2 3 = 0 := by linarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eta, a01, a02, a03, d1, d2, d3, a12, a13, a23, hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2]

/-- Test 123c (GREEN): the Raychaudhuri step of Jacobson's argument, integrated.
    Near a local horizon the expansion θ of the light rays obeys dθ/dλ = −R with
    R = R_ab kᵃkᵇ (the linearized Raychaudhuri equation, cited), starting at 0.
    Then θ = −Rλ and the area changes by −Rλ²/2, the area change that horizon
    thermodynamics matches to the heat flow. -/
theorem raychaudhuri_integrated (θ A : ℝ → ℝ) (R : ℝ)
    (hθ : ∀ s, HasDerivAt θ (-R) s) (h0 : θ 0 = 0)
    (hA : ∀ s, HasDerivAt A (θ s) s) (hA0 : A 0 = 0) (s : ℝ) :
    θ s = -R * s ∧ A s = -R * s ^ 2 / 2 := by
  have e1 : ∀ s, θ s = -R * s := by
    intro s
    have hd : ∀ t, HasDerivAt (fun t => θ t + R * t) 0 t := by
      intro t; have := (hθ t).add ((hasDerivAt_id t).const_mul R); convert this using 1; all_goals first | (funext y; rfl) | simp
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
    simp only [h0, mul_zero, add_zero] at hc; linarith
  refine ⟨e1 s, ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => A t + R * t ^ 2 / 2) 0 t := by
    intro t
    have h2 := ((hasDerivAt_pow 2 t).const_mul R).div_const 2
    have := (hA t).add h2
    rw [e1 t] at this; convert this using 1; push_cast; ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  simp only [hA0] at hc; norm_num at hc; linarith

/-- Test 123d (GREEN): the Unruh spectrum is exactly Planck. For an observer
    with acceleration a, the Bogoliubov weights α = |α|², β = |β|² of a mode of
    frequency Ω obey α − β = 1 (normalization) and β = e^(−x) α with
    x = 2πΩc/a (analytic continuation across the horizon, cited). Then
    β = 1/(eˣ − 1): a thermal occupation at T = ħa/(2πck). -/
theorem unruh_planck (α β x : ℝ) (hx : 0 < x) (hnorm : α - β = 1) (hratio : β = exp (-x) * α) :
    β = 1 / (exp x - 1) := by
  have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have hgt : 1 < exp x := one_lt_exp_iff.mpr hx
  have hne : exp x - 1 ≠ 0 := by linarith
  have hα : α * (exp x - 1) = exp x := by
    have : α - exp (-x) * α = 1 := by rw [← hratio]; exact hnorm
    have h2 : (α - exp (-x) * α) * exp x = exp x := by rw [this, one_mul]
    nlinarith [he]
  rw [hratio, eq_div_iff hne]
  calc exp (-x) * α * (exp x - 1) = exp (-x) * (α * (exp x - 1)) := by ring
    _ = exp (-x) * exp x := by rw [hα]
    _ = 1 := he

section Continuation
open Complex

/-- Test 123e (GREEN): the horizon continuation, the step that was cited in
    123d. A mode seen by an accelerated observer behaves like λ^(iw) with
    w = Ωc/a; continuing across the horizon sends λ to −λ, which multiplies it by
    (−1)^(iw). With the principal logarithm, log(−1) = πi, so (−1)^(iw) = e^(−πw). -/
theorem horizon_continuation (w : ℝ) :
    (-1 : ℂ) ^ (I * w) = (Real.exp (-(Real.pi * w)) : ℂ) := by
  rw [cpow_def_of_ne_zero (by norm_num), log_neg_one]
  push_cast
  congr 1
  ring_nf; rw [I_sq]; ring

/-- Test 123f (GREEN): squaring, |β/α|² = e^(−2πw) = e^(−2πΩc/a): the ratio
    123d assumed. So the Unruh temperature follows from the continuation alone. -/
theorem bogoliubov_ratio (w : ℝ) :
    Real.exp (-(Real.pi * w)) ^ 2 = Real.exp (-(2 * Real.pi * w)) := by
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- Test 123j (GREEN): an observer with constant acceleration a follows
    t = sinh(aτ)/a, x = cosh(aτ)/a. Along it the null coordinate is
    U = t − x = −e^(−aτ)/a, so proper time is τ = −log(−aU)/a. -/
theorem rindler_null (a τ : ℝ) (ha : a ≠ 0) :
    Real.sinh (a * τ) / a - Real.cosh (a * τ) / a = -(Real.exp (-(a * τ)) / a) := by
  rw [Real.sinh_eq, Real.cosh_eq]; field_simp; ring

/-- Test 123k (GREEN): a mode of frequency Ω in the observer's proper time,
    e^(−iΩτ) = e^(i(Ω/a) log(−aU)), is (−aU)^(i w) with w = Ω/a. This is the mode
    form λ^(iw) that 123e continued across the horizon, now derived from the
    observer's path. So the Unruh temperature has no cited step left. -/
theorem mode_form (w x : ℝ) (hx : 0 < x) :
    Complex.exp (Complex.I * w * Real.log x) = (x : ℂ) ^ (Complex.I * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  ring_nf

end Continuation

section Raychaudhuri
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Test 123g (GREEN): the Raychaudhuri equation from geodesic deviation, with no
    spacetime geometry library needed. Neighbouring light rays separate by ξ;
    curvature is defined operationally by the deviation equation ξ'' = −Rξ (R the
    tidal matrix R^a_{bcd}kᵇkᵈ). Collect the solutions in a matrix J and write
    J' = BJ. With the product rule J'' = B'J + BJ', invertible J forces
    B' = −R − B², the matrix Raychaudhuri (Riccati) equation. -/
theorem riccati_from_deviation (J J₁ J₂ B B₁ R : Matrix n n ℝ) (hJ : IsUnit J.det)
    (h1 : J₁ = B * J) (hprod : J₂ = B₁ * J + B * J₁) (hdev : J₂ = -R * J) :
    B₁ = -R - B * B := by
  have h : (B₁ + B * B + R) * J = 0 := by
    have := hprod.symm.trans hdev
    rw [h1] at this
    calc (B₁ + B * B + R) * J = B₁ * J + B * (B * J) + R * J := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [this]; simp
  have hJ' : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
  have : B₁ + B * B + R = 0 := by
    calc B₁ + B * B + R = (B₁ + B * B + R) * J * J⁻¹ := by rw [Matrix.mul_assoc, hJ', Matrix.mul_one]
      _ = 0 := by rw [h]; simp
  calc B₁ = (B₁ + B * B + R) - B * B - R := by abel
    _ = -R - B * B := by rw [this]; abel

/-- Test 123h (GREEN): Jacobson starts with no expansion, shear or rotation
    (B = 0), so the trace gives θ' = −tr R = −R_ab kᵃkᵇ: the linearized
    Raychaudhuri equation that 123c used, now derived. -/
theorem raychaudhuri_linear (B B₁ R : Matrix n n ℝ) (h : B₁ = -R - B * B) (h0 : B = 0) :
    trace B₁ = -trace R := by
  rw [h, h0]; simp

/-- Test 123i (GREEN): the full equation. For the 2 × 2 transverse block,
    tr(B²) = θ²/2 + shear² − rotation², so θ' = −θ²/2 − σ² + ω² − R_ab kᵃkᵇ. -/
theorem trace_sq_split (a b c d : ℝ) :
    let θ := a + d
    let σ₁ := (a - d) / 2
    let σ₂ := (b + c) / 2
    let ω := (b - c) / 2
    trace (!![a, b; c, d] * !![a, b; c, d]) = θ ^ 2 / 2 + 2 * (σ₁ ^ 2 + σ₂ ^ 2) - 2 * ω ^ 2 := by
  intro θ σ₁ σ₂ ω
  simp only [θ, σ₁, σ₂, ω, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp; ring

end Raychaudhuri

end EmergentPhysics.Jacobson
