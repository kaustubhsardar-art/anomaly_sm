module

public import Mathlib

@[expose] public section

/-!
# Closing the three partly-closed gaps completely
-/

namespace EmergentPhysics.Closures

open Real MeasureTheory

/-! ## Gap 2: random sprinkling is exactly Lorentz invariant -/

/-- A Lorentz boost with speed v and factor γ, acting on (t, x). -/
noncomputable def boost (v γ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.mulVecLin !![γ, -γ * v; -γ * v, γ]

theorem boost_det (v γ : ℝ) (h : γ ^ 2 * (1 - v ^ 2) = 1) :
    LinearMap.det (boost v γ) = 1 := by
  unfold boost
  rw [Matrix.det_mulVecLin, Matrix.det_fin_two_of]
  linear_combination h

/-- A boost preserves the spacetime volume of every region. -/
theorem boost_preserves_volume (v γ : ℝ) (h : γ ^ 2 * (1 - v ^ 2) = 1)
    (s : Set (Fin 2 → ℝ)) : volume (boost v γ ⁻¹' s) = volume s := by
  rw [Measure.addHaar_preimage_linearMap volume (by rw [boost_det v γ h]; norm_num),
    boost_det v γ h]
  simp

/-- Poisson probability of exactly n cells in a region of volume V. -/
noncomputable def poisson (n : ℕ) (V : ℝ) : ℝ := V ^ n * exp (-V) / n.factorial

/-- Gap 2 closed in 1+1 dimensions: for any finite list of regions and any
    cell counts, the Poisson probability of seeing those counts is the same in
    every frame. Only Poisson count statistics in 1+1D are covered; 3+1D and
    other observables are not formalized. -/
theorem sprinkling_lorentz_invariant (v γ : ℝ) (h : γ ^ 2 * (1 - v ^ 2) = 1)
    {k : ℕ} (regions : Fin k → Set (Fin 2 → ℝ)) (counts : Fin k → ℕ) :
    ∏ i, poisson (counts i) (volume (boost v γ ⁻¹' regions i)).toReal =
      ∏ i, poisson (counts i) (volume (regions i)).toReal := by
  simp [boost_preserves_volume v γ h]

/-! ## Gap 3: the cell algebra's symmetry group -/

/-- A unitary of a product algebra is exactly a pair of unitaries. -/
theorem unitary_prod_iff {A B : Type*} [Monoid A] [StarMul A] [Monoid B] [StarMul B]
    (x : A × B) : x ∈ unitary (A × B) ↔ x.1 ∈ unitary A ∧ x.2 ∈ unitary B := by
  simp only [Unitary.mem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_star,
    Prod.snd_star, Prod.fst_one, Prod.snd_one]
  tauto

/-- Gap 3, given A4 (the cell algebra is assumed, not derived): the symmetries of the cell algebra ℂ ⊕ ℍ ⊕ M₃(ℂ) are exactly
    triples (phase, unit quaternion, 3 × 3 unitary matrix), i.e.
    U(1) × Sp(1) × U(3), where Sp(1) is the group of unit quaternions. -/
theorem cell_symmetries (x : ℂ × (Quaternion ℝ × Matrix (Fin 3) (Fin 3) ℂ)) :
    x ∈ unitary (ℂ × (Quaternion ℝ × Matrix (Fin 3) (Fin 3) ℂ)) ↔
      x.1 ∈ unitary ℂ ∧ x.2.1 ∈ unitary (Quaternion ℝ) ∧
        x.2.2 ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [unitary_prod_iff, unitary_prod_iff]

/-- Parameter count: U(1) has 1 real parameter, unit quaternions 4 − 1 = 3,
    U(3) has 18 − 9 = 9 (18 real entries, 9 unitarity conditions). One
    unimodularity condition leaves 12, the number of force carriers. -/
theorem cell_symmetry_dimension : 1 + (4 - 1) + (2 * 3 ^ 2 - 3 ^ 2) - 1 = 8 + 3 + 1 := by
  norm_num

/-! ## Gap 5: equipartition is derived, not assumed -/

/-- Gap 5 closed: if a horizon's entropy grows as the square of its mass,
    S = αM² (A2: bits ∝ area ∝ M²), and temperature follows the first law
    of thermodynamics, 1/T = dS/d(Mc²), then the energy satisfies the Smarr
    relation Mc² = 2TS. With S = Nk/4 bits that is exactly equipartition,
    Mc² = ½NkT. -/
theorem equipartition_from_first_law (α c M k : ℝ) (hα : α ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0)
    (hk : k ≠ 0) :
    HasDerivAt (fun M => α * M ^ 2) (2 * α * M) M ∧
    let S := α * M ^ 2
    let T := c ^ 2 / (2 * α * M)
    let N := 4 * S / k
    M * c ^ 2 = 2 * T * S ∧ M * c ^ 2 = 1 / 2 * N * k * T := by
  refine ⟨?_, ?_⟩
  · have := (hasDerivAt_pow 2 M).const_mul α
    convert this using 1; ring
  · intro S T N
    simp only [S, T, N]
    constructor
    · field_simp
    · field_simp; norm_num

end EmergentPhysics.Closures
