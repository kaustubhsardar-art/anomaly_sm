module

public import Mathlib

@[expose] public section

/-!
# Why horizon cells are full

Input H said each horizon cell holds one full bit. Here it is derived from rule 2
and the second law: a horizon in equilibrium is in its maximum-entropy state,
rule 2 caps n cells at n·log 2 nats, and the maximally mixed state reaches that
cap. So the maximum is the cap, every cell is full, and with S = A/4 the area
per bit is 4·log 2 Planck areas.
-/

namespace EmergentPhysics.Saturation

open Real

/-- Test 116 (GREEN): if the horizon entropy S is at most n·log 2 (rule 2), and
no achievable entropy exceeds it (equilibrium, the second law), then S = n·log 2.
With S = A/4 in Planck units, each bit takes area 4·log 2. This replaces input H.
The premise left is the second law: equilibrium horizons maximize entropy. -/
theorem horizon_full (n A S : ℝ) (hn : 0 < n) (hbound : S ≤ n * log 2)
    (hmax : ∀ s, 0 ≤ s → s ≤ n * log 2 → s ≤ S) (hBH : S = A / 4) :
    S = n * log 2 ∧ A / n = 4 * log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hS : S = n * log 2 :=
    le_antisymm hbound (hmax _ (by positivity) le_rfl)
  refine ⟨hS, ?_⟩
  have hA : A = 4 * (n * log 2) := by linarith
  rw [hA]; field_simp

end EmergentPhysics.Saturation
