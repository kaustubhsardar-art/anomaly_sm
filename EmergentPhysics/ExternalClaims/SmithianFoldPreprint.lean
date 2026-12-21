module

public import Mathlib

@[expose] public section

/-!
# TDD tests 12–13: claims from the Smithian Fold Theory preprint

Source: M. Smith, "Theory of Everything Proven in Lean 4 — Smithian Fold
Theory", Zenodo 10.5281/zenodo.25120662 (v0.12, not peer reviewed).
-/

namespace EmergentPhysics.Zenodo

/-! ## Test 12: the fine-structure fraction -/

def sftAlphaInv : ℚ := 503846395469 / 3676744786
def codataCenter : ℚ := 137035999177 / 1000000000
def codataUnc    : ℚ := 21 / 1000000000

def InCodata (x : ℚ) : Prop := |x - codataCenter| ≤ codataUnc

/-- Test 12a (GREEN): the preprint's fraction lies in the CODATA 2022 band. -/
theorem sft_alpha_in_band : InCodata sftAlphaInv := by
  norm_num [InCodata, sftAlphaInv, codataCenter, codataUnc, abs_le]

/-- Test 12b (GREEN): a fraction with a 5-digit denominator also lies in the
    band, so landing in it is not evidence for any particular derivation. -/
theorem small_fraction_in_band : InCodata (11320955 / 82613) := by
  norm_num [InCodata, codataCenter, codataUnc, abs_le]

/-- Test 12c (GREEN): matching a constant with a fraction is cheap in general.
    For any real number ξ and any bound n, some fraction with denominator at
    most n lies within 1/((n + 1) · den) of ξ (Dirichlet). So a fraction with a
    ten-digit denominator can match any constant to about twenty digits,
    whatever the constant is. -/
theorem any_constant_has_close_fraction (ξ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ q : ℚ, |ξ - q| ≤ 1 / (((n : ℝ) + 1) * q.den) ∧ q.den ≤ n :=
  Real.exists_rat_abs_sub_le_and_den_le ξ hn

/-! ## Test 13: exact local conservation on the lattice

Charge moves between cells by a flux `J a b` (from `a` into `b`). A flux is
physical when what leaves `a` enters `b`: `J a b = -J b a`. -/

variable {α : Type*} [Fintype α]

/-- Test 13a (GREEN): antisymmetric flux conserves total charge each tick. -/
theorem charge_conserved (ρ : α → ℤ) (J : α → α → ℤ)
    (hJ : ∀ a b, J a b = -J b a) :
    ∑ c, (ρ c + ∑ c', J c' c) = ∑ c, ρ c := by
  rw [Finset.sum_add_distrib]
  have swap : ∑ c, ∑ c', J c' c = ∑ c, ∑ c', J c c' := Finset.sum_comm
  have neg : ∑ c, ∑ c', J c c' = -∑ c, ∑ c', J c' c := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c' _ => hJ c c'
  have zero : ∑ c, ∑ c', J c' c = 0 := by linarith
  rw [zero, add_zero]

/-- Superseded: a flux that is not antisymmetric creates charge from nothing.
    Two cells, one unit flows out of cell 0 but two units arrive at cell 1. -/
theorem nonantisymmetric_flux_fails :
    ¬ ∀ (ρ : Fin 2 → ℤ) (J : Fin 2 → Fin 2 → ℤ),
      ∑ c, (ρ c + ∑ c', J c' c) = ∑ c, ρ c := by
  intro h
  have := h (fun _ => 0) (fun a b => if a = 0 ∧ b = 1 then 2 else
    if a = 1 ∧ b = 0 then -1 else 0)
  revert this
  decide

end EmergentPhysics.Zenodo
