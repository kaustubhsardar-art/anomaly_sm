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

* M6: the invariance criterion used in M4 is proved: a monomial is kept by the
  group {a : Σaᵢ = 0 mod 5} exactly when its exponents are all congruent mod 5.
* M7: Batyrev's formula, fed with lattice-point counts of the quintic's
  polytope Δ and its dual Δ*, gives h¹¹ = 1 and h²¹ = 101; exchanging Δ and Δ*
  gives the mirror's (101, 1). All point counts are proved.

Cited, not proved: Batyrev's formula itself (1994), which links lattice points
to Hodge numbers through toric geometry. It replaces the two earlier citations
(Lefschetz for h¹¹ = 1, and the orbifold resolution for the mirror's
h¹¹ = 101); Mathlib has no singular cohomology of varieties to prove either.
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

/-! ## M6: the invariance criterion -/

/-- Test M6 (GREEN): the phase rotation xᵢ ↦ ω^{aᵢ} xᵢ with Σ aᵢ = 0 multiplies
    x^m by ω^{Σ aᵢ mᵢ}. So x^m is kept by every such rotation exactly when all
    exponents are congruent mod 5. Proved for any number of variables. -/
theorem invariant_iff_congruent {n : ℕ} (m : Fin (n + 1) → ZMod 5) :
    (∀ a : Fin (n + 1) → ZMod 5, ∑ i, a i = 0 → ∑ i, a i * m i = 0) ↔ ∀ i, m i = m 0 := by
  constructor
  · intro h i
    by_cases hi : i = 0
    · rw [hi]
    have := h (fun j => if j = i then 1 else if j = 0 then -1 else 0) (by
      simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', Ne.symm hi])
    simp only [ite_mul, one_mul, neg_mul, zero_mul] at this
    rw [Finset.sum_ite, Finset.sum_ite] at this
    simp [Finset.filter_eq', Finset.filter_ne', Ne.symm hi] at this
    linear_combination this
  · intro h a ha
    simp_rw [h]; rw [← Finset.sum_mul, ha, zero_mul]

/-! ## M7: Batyrev's lattice-point counts

Coordinates on the quintic's polytope Δ: degree-5 exponent vectors (M4a). Its
dual Δ* is the simplex with vertices e₁, …, e₄ and −(e₁ + e₂ + e₃ + e₄) in ℤ⁴.
Batyrev's formula for a reflexive 4-polytope:

h²¹ = l(Δ) − 5 − Σ_{facets Γ of Δ} l*(Γ) + Σ_{2-faces Θ of Δ} l*(Θ) l*(Θ*),

and h¹¹ is the same with Δ and Δ* exchanged. Here l counts lattice points and
l* interior lattice points. -/

/-- Test M7a (GREEN): interior points of a facet of Δ (one exponent 0, the other
    four at least 1): 4. Δ has 5 facets, so they contribute 20. -/
theorem facet_interior :
    (degreeFive.filter (fun m => m.headD 1 == 0 && (m.drop 1).all (· ≥ 1))).length = 4 := by
  decide +kernel

/-- Test M7b (GREEN): interior points of a 2-face of Δ (two exponents 0, three
    at least 1): 6. -/
theorem two_face_interior :
    (degreeFive.filter (fun m => m.take 2 == [0, 0] && (m.drop 2).all (· ≥ 1))).length = 6 := by
  decide +kernel

/-- Lattice points of ℤ⁴ in the box [−1, 1]⁴. -/
def box : List (List ℤ) := do
  let a ← [-1, 0, 1]; let b ← [-1, 0, 1]; let c ← [-1, 0, 1]; let d ← [-1, 0, 1]
  pure [a, b, c, d]

/-- Membership in Δ*: ⟨v, x⟩ ≥ −1 for each vertex v of Δ. With Δ moved so its
    interior point (1,1,1,1,1) is the origin and written in the first four
    coordinates, the vertices are 5eⱼ − (1,1,1,1) for j < 4, pairing to
    5xⱼ − Σx, and −(1,1,1,1), pairing to −Σx. Δ* has vertices e₁, …, e₄ and
    −(1,1,1,1), all inside the box. -/
def inDual (x : List ℤ) : Bool :=
  (-(x.sum) ≥ -1) && (List.range 4).all (fun i => 5 * x.getD i 0 - x.sum ≥ -1)

/-- Test M7c (GREEN): Δ* has exactly 6 lattice points (its 5 vertices and the
    origin), and Δ* lies in the box because its vertices do. -/
theorem dual_points : (box.filter inDual).length = 6 := by decide +kernel

/-- Test M7d (GREEN): so Δ* has no interior points on any face of dimension
    1 to 3 (6 points = 5 vertices + the origin, which is interior to Δ*).
    Batyrev then gives h¹¹ = 6 − 5 − 0 + 0 = 1 and
    h²¹ = 126 − 5 − 5·4 + (2-face terms, each 6 · 0) = 101. -/
theorem batyrev_quintic :
    (6 : ℤ) - 5 - 0 + 0 = 1 ∧ (126 : ℤ) - 5 - 5 * 4 + 10 * (6 * 0) = 101 := by norm_num

/-- Test M7e (GREEN): exchanging Δ and Δ* exchanges the two Batyrev sums, so
    the mirror has (h¹¹, h²¹) = (101, 1), matching M4 for h²¹. -/
theorem batyrev_mirror :
    ((126 : ℤ) - 5 - 5 * 4 + 10 * (6 * 0), (6 : ℤ) - 5 - 0 + 0) = (101, 1) := by norm_num

end EmergentPhysics.Mirror
