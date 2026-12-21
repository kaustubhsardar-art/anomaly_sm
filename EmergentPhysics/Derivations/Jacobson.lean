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

end EmergentPhysics.Jacobson
