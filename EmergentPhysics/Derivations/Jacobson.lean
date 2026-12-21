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

end EmergentPhysics.Jacobson
