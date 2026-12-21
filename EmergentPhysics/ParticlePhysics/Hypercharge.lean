module

public import Mathlib.Tactic

@[expose] public section

/-!
# TDD test 1: do anomaly conditions force the Standard Model hypercharges?

Unknown charges (6 × Y): q (Q_L), u (u^c), d (d^c), l (L), e (e^c).
-/

namespace EmergentPhysics.Hypercharge

/-- The four perturbative anomaly conditions for one generation. -/
def AnomalyFree (q u d l e : ℤ) : Prop :=
  2*q + u + d = 0 ∧                                  -- SU(3)²·U(1)
  3*q + l = 0 ∧                                      -- SU(2)²·U(1)
  6*q + 3*u + 3*d + 2*l + e = 0 ∧                    -- grav²·U(1)
  6*q^3 + 3*u^3 + 3*d^3 + 2*l^3 + e^3 = 0            -- U(1)³

/-- Theory v1 claim: anomaly freedom alone gives SM charges (up to u ↔ d).
    SUPERSEDED by v2: false. Counterexample q = 0, u = 1, d = -1, l = 0, e = 0. -/
theorem v1_fails :
    ¬ ∀ q u d l e : ℤ, AnomalyFree q u d l e →
      (u = -4*q ∧ d = 2*q) ∨ (u = 2*q ∧ d = -4*q) := by
  intro h
  have := h 0 1 (-1) 0 0 (by norm_num [AnomalyFree])
  norm_num at this

/-- Theory v2: add one observation, the electron is charged (e ≠ 0).
    GREEN: anomaly freedom then fixes every ratio, up to u ↔ d. -/
theorem v2_charges_unique (q u d l e : ℤ)
    (h : AnomalyFree q u d l e) (he0 : e ≠ 0) :
    l = -3*q ∧ e = 6*q ∧
      ((u = -4*q ∧ d = 2*q) ∨ (u = 2*q ∧ d = -4*q)) := by
  obtain ⟨h3, h2, hg, hc⟩ := h
  have hl : l = -3*q := by linarith
  have he : e = 6*q := by linarith
  have hd : d = -2*q - u := by linarith
  have key : 18 * (q * ((u + 4*q) * (u - 2*q))) = 0 := by
    subst hl he hd; linear_combination -hc
  have hq : q ≠ 0 := by rintro rfl; simp_all
  have hprod : (u + 4*q) * (u - 2*q) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · norm_num at h
    · exact (mul_eq_zero.mp h).resolve_left hq
  refine ⟨hl, he, ?_⟩
  rcases mul_eq_zero.mp hprod with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end EmergentPhysics.Hypercharge
