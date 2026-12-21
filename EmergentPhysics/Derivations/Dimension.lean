module

public import Mathlib

@[expose] public section

/-!
# The cells measure their own dimension

A step on geometry from the graph. Count which pairs of cells are causally
related. In d dimensions the expected fraction is the Myrheim-Meyer value
Γ(d+1)Γ(d/2)/(2Γ(3d/2)). Lean proves the 1+1D count from scratch (122) and
the 2D and 4D values of the formula (122b, 122c). Still open: that a random
graph built by the rules has the 4D value, and smoothness beyond dimension.
-/

namespace EmergentPhysics.Dimension

/-- Test 122 (GREEN): in a 1+1D sprinkle, light-cone coordinates make the
    causal order of n cells a random permutation (a 2D order). For any two
    cells, exactly half of all permutations relate them in a given direction,
    so the expected fraction of related pairs is 1/2. -/
theorem half_related {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    2 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i < σ j)).card
      = Fintype.card (Equiv.Perm (Fin n)) := by
  set A := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i < σ j)
  set B := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j < σ i)
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun σ _ => σ * Equiv.swap i j)
    · intro σ hσ; simp [A, B] at hσ ⊢; simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hσ
    · intro a _ b _ h; simpa using h
    · intro τ hτ; refine ⟨τ * Equiv.swap i j, ?_, ?_⟩
      · simp [A, B] at hτ ⊢; simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hτ
      · simp [mul_assoc]
  have hU : A ∪ B = Finset.univ := by
    ext σ; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have : σ i ≠ σ j := fun h => hij (σ.injective h)
    omega
  have hD : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
  rw [← Finset.card_univ, ← hU, Finset.card_union_of_disjoint hD, ← hAB]; ring

/-- The Myrheim-Meyer ordering fraction of a d-dimensional Minkowski interval:
    the expected share of related pairs (Myrheim 1978, Meyer 1988, cited). -/
noncomputable def orderingFraction (d : ℝ) : ℝ :=
  Real.Gamma (d + 1) * Real.Gamma (d / 2) / (2 * Real.Gamma (3 * d / 2))

/-- Test 122b (GREEN): in 2 dimensions the fraction is 1/2, matching 122. -/
theorem fraction_two : orderingFraction 2 = 1 / 2 := by
  have h1 : Real.Gamma (2 + 1) = 2 := by
    rw [show (2:ℝ) + 1 = (2:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have h2 : Real.Gamma (2 / 2) = 1 := by norm_num
  have h3 : Real.Gamma (3 * 2 / 2) = 2 := by
    rw [show (3:ℝ) * 2 / 2 = (2:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  unfold orderingFraction; rw [h1, h2, h3]; norm_num

/-- Test 122c (GREEN): in 4 dimensions it is 1/10, so the graph can tell 2D from
    4D by counting related pairs. -/
theorem fraction_four : orderingFraction 4 = 1 / 10 := by
  have h1 : Real.Gamma (4 + 1) = 24 := by
    rw [show (4:ℝ) + 1 = (4:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have h2 : Real.Gamma (4 / 2) = 1 := by
    rw [show (4:ℝ) / 2 = (1:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have h3 : Real.Gamma (3 * 4 / 2) = 120 := by
    rw [show (3:ℝ) * 4 / 2 = (5:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  unfold orderingFraction; rw [h1, h2, h3]; norm_num

end EmergentPhysics.Dimension
