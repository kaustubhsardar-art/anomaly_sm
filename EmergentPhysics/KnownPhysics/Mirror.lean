module

public import Mathlib

@[expose] public section

/-!
# Greene-Plesser mirror symmetry for the quintic: the counting core

Greene and Plesser (1990) built the mirror of the quintic threefold, a
Calabi-Yau space used in string theory. The quintic has Hodge numbers
h¹¹ = 1, h²¹ = 101; its mirror has them swapped, h¹¹ = 101, h²¹ = 1, so the
Euler characteristic χ = 2(h¹¹ − h²¹) flips from −200 to +200.

The full statement (the two string theories are equivalent) is physics, not a
theorem. What is proved here is the arithmetic behind the numbers:

* M1: there are 126 quintic monomials in 5 variables (stars and bars).
* M2: removing the 25 coordinate changes of GL(5) leaves h²¹ = 101.
* M3: the Chern class (1 + H)⁵/(1 + 5H) has c₁ = 0 (Calabi-Yau), c₂ = 10H²,
  c₃ = −40H³; with ∫H³ = 5 this gives χ = −200, matching 2(1 − 101).
* M4: the mirror's deformations are the 6 quintic monomials invariant under the
  Greene-Plesser group (all exponents congruent mod 5); removing 5 rescalings
  leaves its h²¹ = 1, the quintic's h¹¹.
* M5: the swap flips χ.

Cited, not proved: h¹¹ = 1 for the quintic (Lefschetz), the mirror's
h¹¹ = 101 (from resolving the orbifold's fixed curves), and that the
invariance condition below is equivalent to invariance under the group.
-/

namespace EmergentPhysics.Mirror

/-- Test M1 (GREEN): degree-5 monomials in 5 variables are multisets of size 5
    from 5 letters, and there are C(9, 5) = 126 of them. -/
theorem quintic_monomials : Fintype.card (Sym (Fin 5) 5) = 126 := by
  rw [Sym.card_sym_eq_choose]; decide

/-- Test M2 (GREEN): the complex deformations of the quintic are its 126
    coefficients modulo GL(5), whose dimension is 5² = 25: h²¹ = 101. -/
theorem quintic_h21 : Fintype.card (Sym (Fin 5) 5) - 5 ^ 2 = 101 := by
  rw [quintic_monomials]; norm_num

/-- Coefficient of Hⁿ in (1 + H)⁵ · (1 + 5H)⁻¹, the total Chern class of the
    quintic, expanded as a power series. -/
def chern (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (Nat.choose 5 k : ℤ) * (-5) ^ (n - k)

/-- Test M3 (GREEN): c₁ = 0, so the quintic is Calabi-Yau; c₂ = 10, c₃ = −40,
    and χ = c₃ · ∫H³ = −40 · 5 = −200 = 2(h¹¹ − h²¹) with h¹¹ = 1, h²¹ = 101. -/
theorem quintic_chern :
    chern 1 = 0 ∧ chern 2 = 10 ∧ chern 3 = -40 ∧ chern 3 * 5 = 2 * (1 - 101) := by
  simp only [chern, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.choose]

/-- Exponent vectors of degree-5 monomials in 5 variables, each exponent 0..5. -/
def degreeFive : List (List ℕ) := do
  let a ← List.range 6; let b ← List.range 6; let c ← List.range 6
  let d ← List.range 6; let e ← List.range 6
  if a + b + c + d + e = 5 then pure [a, b, c, d, e] else []

/-- Test M4a (GREEN): there are 126 of them, matching M1. -/
theorem degreeFive_count : degreeFive.length = 126 := by decide +kernel

/-- Test M4 (GREEN): those with all exponents congruent mod 5 (the monomials
    kept by the Greene-Plesser group (ℤ/5)³) number 6: the five xᵢ⁵ and
    x₁x₂x₃x₄x₅. Removing 5 rescalings leaves one deformation, the mirror's
    h²¹ = 1, equal to the quintic's h¹¹. -/
theorem mirror_h21 :
    (degreeFive.filter (fun m => m.all (fun e => e % 5 == m.headD 0 % 5))).length = 6 ∧
      6 - 5 = 1 := by decide +kernel

/-- Test M5 (GREEN): swapping h¹¹ and h²¹ flips the sign of χ. -/
theorem mirror_flips_euler (a b : ℤ) : 2 * (b - a) = -(2 * (a - b)) := by ring

/-- Test M5b (GREEN): for the quintic pair, χ goes from −200 to +200. -/
theorem quintic_mirror_euler : 2 * ((1 : ℤ) - 101) = -200 ∧ 2 * ((101 : ℤ) - 1) = 200 := by
  norm_num

end EmergentPhysics.Mirror
