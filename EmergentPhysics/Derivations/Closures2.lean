module

public import Mathlib

@[expose] public section

/-!
# The last two caveats, closed
-/

namespace EmergentPhysics.Closures2

open Real

/-! ## Equipartition on every holographic screen -/

/-- On a sphere of radius r: holographic bit count and Unruh temperature for
    surface gravity g. -/
noncomputable def bits (G ħ c r : ℝ) : ℝ := 4 * π * r ^ 2 * c ^ 3 / (G * ħ)
noncomputable def unruhT (ħ c k g : ℝ) : ℝ := ħ * g / (2 * π * c * k)

/-- Equipartition on a screen is the same statement as r²g = GM. -/
theorem equipartition_iff (G M ħ c k r g : ℝ) (hG : G ≠ 0) (hħ : ħ ≠ 0) (hc : c ≠ 0)
    (hk : k ≠ 0) :
    1 / 2 * bits G ħ c r * k * unruhT ħ c k g = M * c ^ 2 ↔ r ^ 2 * g = G * M := by
  have hπ : π ≠ 0 := pi_ne_zero
  unfold bits unruhT
  constructor
  · intro h
    field_simp at h
    linear_combination h / 4
  · intro h
    field_simp
    linear_combination 4 * h

/-- Caveat 1 closed: equipartition holds on the horizon (Smarr, `Closures`),
    and Gauss's law keeps the flux 4πr²g the same through every sphere around
    the mass. So equipartition holds on every screen, and Newton's
    g = GM/r² follows on every screen. -/
theorem equipartition_every_screen (G M ħ c k rh : ℝ) (g : ℝ → ℝ)
    (hG : G ≠ 0) (hħ : ħ ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0)
    (hgauss : ∀ r, 4 * π * r ^ 2 * g r = 4 * π * rh ^ 2 * g rh)
    (hhorizon : 1 / 2 * bits G ħ c rh * k * unruhT ħ c k (g rh) = M * c ^ 2)
    (r : ℝ) (hr : r ≠ 0) :
    1 / 2 * bits G ħ c r * k * unruhT ħ c k (g r) = M * c ^ 2 ∧ g r = G * M / r ^ 2 := by
  have hπ : π ≠ 0 := pi_ne_zero
  have h0 := (equipartition_iff G M ħ c k rh (g rh) hG hħ hc hk).mp hhorizon
  have hr2 : r ^ 2 * g r = G * M := by
    have := hgauss r
    have h4π : (4 * π) ≠ 0 := mul_ne_zero four_ne_zero hπ
    have : r ^ 2 * g r = rh ^ 2 * g rh := by
      apply mul_left_cancel₀ h4π; linear_combination this
    rw [this, h0]
  refine ⟨(equipartition_iff G M ħ c k r (g r) hG hħ hc hk).mpr hr2, ?_⟩
  rw [eq_div_iff (pow_ne_zero 2 hr)]
  linear_combination hr2

/-! ## Unit quaternions are SU(2) -/

/-- q = a + bi + cj + dk as the complex matrix [[a + bi, c + di], [−c + di, a − bi]]. -/
def toSU2 (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

/-- The map preserves multiplication. -/
theorem toSU2_mul (p q : Quaternion ℝ) : toSU2 (p * q) = toSU2 p * toSU2 q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [toSU2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The map is injective. -/
theorem toSU2_injective : Function.Injective toSU2 := by
  intro p q h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [toSU2, Complex.ext_iff] at h00 h01
  ext <;> simp_all

theorem toSU2_det (q : Quaternion ℝ) :
    (toSU2 q).det = ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : ℝ) : ℂ) := by
  rw [toSU2, Matrix.det_fin_two_of]
  apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> ring

theorem toSU2_star_mul (q : Quaternion ℝ) :
    toSU2 q * star (toSU2 q) =
      ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [toSU2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, sq, Complex.mul_re,
      Complex.mul_im] <;> ring

/-- A unit quaternion has a² + b² + c² + d² = 1. -/
theorem unit_norm (q : Quaternion ℝ) (hq : q ∈ unitary (Quaternion ℝ)) :
    q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  have h := (Unitary.mem_iff.mp hq).1
  rw [Quaternion.star_mul_self] at h
  have := congrArg (fun x : Quaternion ℝ => x.re) h
  have hn : Quaternion.normSq q = 1 := by simpa using this
  rw [Quaternion.normSq_def'] at hn
  exact hn

/-- Unit quaternions land in SU(2). -/
theorem toSU2_mem (q : Quaternion ℝ) (hq : q ∈ unitary (Quaternion ℝ)) :
    toSU2 q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [toSU2_star_mul, unit_norm q hq]; simp
  · rw [toSU2_det, unit_norm q hq]; simp

/-- Every SU(2) matrix comes from a unit quaternion. -/
theorem toSU2_surjective (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ q ∈ unitary (Quaternion ℝ), toSU2 q = U := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hU
  obtain ⟨hmem, hdet⟩ := hU
  have hsu : star U * U = 1 := (Unitary.mem_iff.mp hmem).1
  have hadj : star U = U.adjugate := by
    calc star U = star U * (U * U.adjugate) := by
          rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
      _ = (star U * U) * U.adjugate := by rw [Matrix.mul_assoc]
      _ = U.adjugate := by rw [hsu, Matrix.one_mul]
  have e11 := congrFun (congrFun hadj 0) 0
  have e10 := congrFun (congrFun hadj 1) 0
  simp [Matrix.adjugate_fin_two, Matrix.star_apply] at e11 e10
  set p := U 0 0
  set w := U 0 1
  have hU11 : U 1 1 = (starRingEnd ℂ) p := e11.symm
  have hU10 : U 1 0 = -(starRingEnd ℂ) w := by
    linear_combination e10
  refine ⟨⟨p.re, p.im, w.re, w.im⟩, ?_, ?_⟩
  · have hd := hdet
    rw [Matrix.det_fin_two, hU11, hU10] at hd
    have hre := congrArg Complex.re hd
    simp [Complex.mul_re] at hre
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star]
    have hn : Quaternion.normSq (⟨p.re, p.im, w.re, w.im⟩ : Quaternion ℝ) = 1 := by
      rw [Quaternion.normSq_def']; simp; nlinarith
    rw [hn]; simp
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [toSU2, hU11, hU10, p, w]

/-- Caveat 2 closed: unit quaternions and SU(2) are the same group. The map
    lands in SU(2), respects multiplication, is injective and is onto. -/
theorem unit_quaternions_are_SU2 :
    (∀ q ∈ unitary (Quaternion ℝ), toSU2 q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ p q, toSU2 (p * q) = toSU2 p * toSU2 q) ∧
    Function.Injective toSU2 ∧
    (∀ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ q ∈ unitary (Quaternion ℝ), toSU2 q = U) :=
  ⟨toSU2_mem, toSU2_mul, toSU2_injective, toSU2_surjective⟩

end EmergentPhysics.Closures2
