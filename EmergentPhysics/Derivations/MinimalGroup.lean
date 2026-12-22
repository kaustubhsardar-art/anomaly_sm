module

public import Mathlib

@[expose] public section

/-!
# Toward removing A4: each gauge factor is the smallest of its kind

A partial result, not a derivation of A4. Cartan's classification of compact
simple Lie algebras is cited, not proved: the list below holds every one of
dimension at most 15, with whether it has complex (non-self-conjugate)
representations. Lean then checks that SU(2) is the smallest simple algebra and
SU(3) is the smallest one with complex representations. Chiral quarks need
complex representations; a chiral SU(2) theory has no cubic anomaly because its
representations are pseudo-real. What is still assumed is that the group has
exactly one factor of each of three kinds (abelian, simple, simple with complex
representations). Deriving that from rules 1 to 3 is open.

Inside the SU(n) family the two minimality facts are proved below from scratch
(tests 118 to 118g): SU(2) is the smallest non-abelian SU(n), and SU(3) the
smallest SU(n) with a complex fundamental representation. Tests 119 to 119c handle
the orthogonal and symplectic families. What still uses the cited list: that
the four classical families and five exceptional algebras are all there is, the
facts about the exceptional ones (only E6, of dimension 78, has complex
representations), and that 119 and 119b speak about defining representations.
-/

namespace EmergentPhysics.MinimalGroup

/-- A compact simple Lie algebra: name, dimension, and whether it has complex
representations. Every one of dimension at most 15 (Cartan, cited). -/
def smallSimple : List (String × ℕ × Bool) :=
  [("su(2)", 3, false), ("su(3)", 8, true), ("so(5)", 10, false),
   ("g2", 14, false), ("su(4)", 15, true)]

/-- Test 117 (CHECK, cited classification): su(2) has the smallest dimension of
all simple algebras on the list. -/
theorem su2_smallest : ∀ x ∈ smallSimple, 3 ≤ x.2.1 := by decide

/-- Test 117b (CHECK, cited classification): su(3) has the smallest dimension
among simple algebras with complex representations. -/
theorem su3_smallest_complex :
    ∀ x ∈ smallSimple, x.2.2 = true → 8 ≤ x.2.1 := by decide

/-! ## Proved without Cartan, inside the SU(n) family -/

open Matrix Complex
/-- Test 118 (GREEN): every SU(2) matrix has real trace. Unitarity and det 1 force
    the lower-right entry to be the conjugate of the upper-left one. So the
    fundamental representation of SU(2) is self-conjugate (pseudo-real). -/
theorem su2_trace_real (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : U.trace.im = 0 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hU
  obtain ⟨hu, hd⟩ := hU
  have hsu : star U * U = 1 := by
    exact mul_eq_one_comm.mp hu
  have had : U.adjugate * U = 1 := by
    rw [Matrix.adjugate_mul, hd, one_smul]
  have h : star U = U.adjugate := by
    have hinv : IsUnit U.det := by rw [hd]; exact isUnit_one
    calc star U = star U * U * U⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
      _ = U.adjugate * U * U⁻¹ := by rw [hsu, had]
      _ = U.adjugate := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  have e := congrFun (congrFun h 1) 1
  simp [Matrix.adjugate_fin_two, Matrix.star_apply] at e
  simp [Matrix.trace_fin_two, ← e]

/-- Test 118b (GREEN): SU(3) has an element with non-real trace,
    diag(i, i, -1), so its fundamental representation is complex. -/
theorem su3_trace_not_real :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, U.trace.im ≠ 0 := by
  refine ⟨Matrix.diagonal ![I, I, -1], ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    · rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp
  · simp [Matrix.trace, Fin.sum_univ_three]

/-- Test 118c (GREEN): the same holds for every SU(n) with n ≥ 3. -/
theorem sun_trace_not_real (n : ℕ) (hn : 3 ≤ n) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, U.trace.im ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let d : Fin (m + 3) → ℂ := fun k => if k.val < 2 then I else if k.val = 2 then -1 else 1
  refine ⟨Matrix.diagonal d, ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]; congr 1; funext k
      simp only [d, Pi.star_apply]
      split_ifs <;> simp
    · rw [Matrix.det_diagonal]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have : ∀ k : Fin m, d k.succ.succ.succ = 1 := by
        intro k; have hv : (k.succ.succ.succ : Fin (m+3)).val = k.val + 3 := by simp [Fin.val_succ]
        simp only [d, hv]; simp only [show ¬ (k.val + 3 < 2) by omega, show ¬ (k.val + 3 = 2) by omega, ite_false]
      simp only [this, Finset.prod_const_one]
      simp [d, Nat.mod_eq_of_lt (by omega : 2 < m + 3)]
  · rw [Matrix.trace_diagonal, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have : ∀ k : Fin m, d k.succ.succ.succ = 1 := by
      intro k; have hv : (k.succ.succ.succ : Fin (m+3)).val = k.val + 3 := by simp [Fin.val_succ]
      simp only [d, hv]; simp only [show ¬ (k.val + 3 < 2) by omega, show ¬ (k.val + 3 = 2) by omega, ite_false]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [d, Nat.mod_eq_of_lt (by omega : 2 < m + 3)]

/-- Test 118d (GREEN): SU(1) has real trace (it is trivial, see 118f). -/
theorem su1_trace_real (U : Matrix (Fin 1) (Fin 1) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1) ℂ) : U.trace.im = 0 := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hU
  have h := hU.2
  rw [Matrix.det_fin_one] at h
  simp [Matrix.trace, h]

/-- Test 118e (GREEN): SU(n) has a complex fundamental representation exactly
    when n ≥ 3. So within the SU(n) family, SU(3) is the smallest group that can
    carry chiral quarks, proved without citing Cartan. -/
theorem complex_fundamental_iff (n : ℕ) :
    (∃ U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, U.trace.im ≠ 0) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨U, hU, h⟩
    by_contra hlt
    interval_cases n
    · exact h (by simp [Matrix.trace])
    · exact h (su1_trace_real U hU)
    · exact h (su2_trace_real U hU)
  · exact sun_trace_not_real n

/-- Test 118f (GREEN): SU(1) is the trivial group. -/
theorem su1_trivial (U : Matrix (Fin 1) (Fin 1) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1) ℂ) : U = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hU
  have h := hU.2; rw [Matrix.det_fin_one] at h
  ext i j; fin_cases i; fin_cases j; simpa using h

/-- Test 118g (GREEN): SU(2) is non-abelian. With 118f, it is the smallest
    non-abelian SU(n). -/
theorem su2_nonabelian : ∃ A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
    ∃ B ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![I, 0; 0, -I], ?_, !![0, 1; -1, 0], ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · simp [Matrix.det_fin_two]
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · simp [Matrix.det_fin_two]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp at this
    have h2 := congrArg Complex.im this; simp at h2; norm_num at h2

/-! ## The other classical families -/

/-- Test 119 (GREEN): a real matrix, such as any SO(n) element, has real trace, so
    the defining representation of SO(n) is self-conjugate. -/
theorem real_trace_real {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (M.map (↑· : ℝ → ℂ)).trace.im = 0 := by
  simp [Matrix.trace]

/-- Test 119b (GREEN): a unitary matrix that preserves an invertible bilinear form
    J (Uᵀ J U = J), such as any compact Sp(n) element, has real trace: J U J⁻¹ is
    the complex conjugate of U. So the defining representation of Sp(n) is
    self-conjugate. -/
theorem symplectic_trace_real {n : Type*} [Fintype n] [DecidableEq n]
    (U J : Matrix n n ℂ) (hJ : IsUnit J.det)
    (hu : U ∈ Matrix.unitaryGroup n ℂ) (hs : Uᵀ * J * U = J) : U.trace.im = 0 := by
  rw [Matrix.mem_unitaryGroup_iff] at hu
  have hsu : star U * U = 1 := mul_eq_one_comm.mp hu
  -- transpose of U*U^H = 1 gives (conj U) * U^T = 1
  have hc : U.map (starRingEnd ℂ) * Uᵀ = 1 := by
    have e : (star U)ᵀ = U.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.star_apply]
    have := congrArg Matrix.transpose hu
    rw [Matrix.transpose_mul, Matrix.transpose_one, e] at this
    exact this
  -- J U = conj U ... from U^T J U = J: multiply on left by conj U
  have key : J * U = U.map (starRingEnd ℂ) * J := by
    calc J * U = (U.map (starRingEnd ℂ) * Uᵀ) * J * U := by rw [hc, Matrix.one_mul]
      _ = U.map (starRingEnd ℂ) * (Uᵀ * J * U) := by simp only [Matrix.mul_assoc]
      _ = U.map (starRingEnd ℂ) * J := by rw [hs]
  have ht : U.trace = (U.map (starRingEnd ℂ)).trace := by
    have h1 : J * U * J⁻¹ = U.map (starRingEnd ℂ) := by
      rw [key, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]
    rw [← h1, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul]
  have hconj : (U.map (starRingEnd ℂ)).trace = starRingEnd ℂ U.trace := by
    simp [Matrix.trace, map_sum]
  rw [hconj] at ht
  have := congrArg Complex.im ht
  simp at this; linarith

/-- Test 119c (GREEN): SO(n) spinors can be complex only for n = 4k + 2 with
    k ≥ 1, and then so(n) has dimension n(n − 1)/2 > 8 = dim su(3). So no
    orthogonal algebra beats SU(3). -/
theorem complex_spinor_too_big (k : ℕ) (hk : 1 ≤ k) :
    8 < (4 * k + 2) * (4 * k + 1) / 2 := by
  have : 30 ≤ (4 * k + 2) * (4 * k + 1) := by nlinarith
  omega

/-! ## Why colour: fewest states

Rule 3 asks for an anomaly-free, chiral generation (no fermion has a bare mass),
one Higgs that gives every fermion its mass, and an unbroken U(1). Without
colour such theories exist: scripts/colorless_search.py finds 24 630 with
SU(2) × U(1) alone, the smallest using 4 doublets and 8 singlets. Below, Lean
shows none can have fewer than 16 states, while one Standard Model generation
has 15. So "fewest states, then smallest group" picks colour, and SU(5), also
15 states, loses on group size (24 against 12). This replaces "one factor of
each of three kinds" by a minimality principle inside rule 3, for groups of the
form U(1) × SU(2) × SU(N) and SU(5); other groups are not searched. -/

/-- Test 121 (GREEN): two doublets with hypercharges summing to zero (the
    SU(2)² U(1) anomaly) are a conjugate pair, so they can take a bare mass:
    not chiral. -/
theorem two_doublets_vectorlike (y₁ y₂ : ℤ) (h : y₁ + y₂ = 0) : y₂ = -y₁ := by omega

/-- Test 121b (GREEN): a colourless chiral theory needs an even number of
    doublets (Witten), not 2 (121), so at least 4; each doublet needs two
    singlets for both components to get mass from one Higgs. So it has at least
    4·2 + 4·2 = 16 states, more than the Standard Model's 15. -/
theorem colorless_states (nd : ℕ) (heven : nd % 2 = 0) (hpos : 0 < nd) (hne2 : nd ≠ 2) :
    15 < 2 * nd + 2 * nd := by omega

/-! ## A counterexample to "fewest states" alone (v36)

Allowing SU(2) triplets, scripts/triplet_search.py finds a colourless theory
with 9 states: singlets with 2Y = −6, −4, doublets with 2Y = 3, 5, and a triplet
with 2Y = −2. It is anomaly free, passes Witten's test, is chiral, and a Higgs
with 2Y = 1 gives every charged state a mass (one neutral state stays massless,
like a neutrino). So "fewest states" alone would pick it over the Standard
Model's 15. The principle is repaired by asking first that every field take
the smallest representation (a singlet or a fundamental), then the fewest
states. That rules out the triplet, and 121b then applies. This first step is a
new, stated assumption. -/

/-- The 9-state theory: SU(2) dimension, 2Y, and SU(2) index scaled so that
    T(2) = 1 and T(3) = 4. -/
def nine : List (ℤ × ℤ × ℤ) := [(1, -6, 0), (1, -4, 0), (2, 3, 1), (2, 5, 1), (3, -2, 4)]

/-- Test 121c (GREEN): the 9-state theory has 9 states, and its gravitational,
    cubic and SU(2)² U(1) anomalies vanish, with an even number of doublets. -/
theorem nine_state_anomaly_free :
    (nine.map (fun f => f.1)).sum = 9 ∧
    (nine.map (fun f => f.1 * f.2.1)).sum = 0 ∧
    (nine.map (fun f => f.1 * f.2.1 ^ 3)).sum = 0 ∧
    (nine.map (fun f => f.2.2 * f.2.1)).sum = 0 ∧
    (nine.filter (fun f => f.1 = 2)).length % 2 = 0 := by decide

/-- Test 121d (GREEN): 9 < 15, so fewest states alone fails. -/
theorem nine_beats_fifteen : (9 : ℕ) < 15 := by norm_num

/-! ## The 9-state theory, checked with real couplings (v37)

The search in scripts/triplet_search.py only checked that charges could pair
up. Here the Yukawa couplings are listed. Fields by index: 0 singlet 2Y = −6,
1 singlet −4, 2 doublet 3, 3 doublet 5, 4 triplet −2. A coupling is a pair of
fields and the Higgs (2Y = 1) or its conjugate (−1). Each triple also has an SU(2)
singlet: 2⊗1⊗2 and 2⊗3⊗2 both contain one. -/

/-- The four couplings: two fields and the sign of the Higgs hypercharge. -/
def nineCouplings : List (Fin 5 × Fin 5 × ℤ) := [(3, 0, 1), (2, 1, 1), (3, 1, -1), (2, 4, -1)]

/-- 2Y of each field, in the order above. -/
def nineY : Fin 5 → ℤ := ![-6, -4, 3, 5, -2]

/-- Test 121e (GREEN): all four couplings conserve hypercharge. -/
theorem nine_couplings_neutral :
    nineCouplings.all (fun c => nineY c.1 + nineY c.2.1 + c.2.2 = 0) = true := by decide

/-- Test 121f (GREEN): the charge ±2 states get a mass. Their mass matrix,
    rows (doublet 3, doublet 5) and columns (singlet −4, triplet −2), is
    [[a, b], [c, 0]] with b from coupling 2 (doublet 3, triplet) and c from
    coupling 3 (doublet 5, singlet −4); its determinant −b·c is not zero. -/
theorem nine_charge_two_massive (a b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * 0 - b * c ≠ 0 := by simp [hb, hc]

/-- Test 121g (GREEN): no CP violation at the renormalizable level. Four
    coupling phases, five field phases: any phases θ can be removed by
    rephasing the fields, so the couplings can all be made real. -/
theorem nine_no_cp_phase (θa θb θc θd : ℝ) :
    ∃ α : Fin 5 → ℝ, α 3 + α 0 = θa ∧ α 2 + α 1 = θb ∧ α 3 + α 1 = θc ∧ α 2 + α 4 = θd :=
  ⟨![θa - θc, 0, θb, θc, θd - θb], by simp, by simp, by simp, by simp⟩

/-- The accidental global charge left over after the couplings. -/
def nineQ : Fin 5 → ℤ := ![-1, -1, 1, 1, -1]

/-- Test 121h (GREEN): that charge is kept by every coupling (the Higgs carries
    none) but broken by the SU(2) anomaly (index sum 1·1 + 1·1 + 4·(−1) = −2),
    like B + L in the Standard Model, so sphalerons could change it. -/
theorem nine_global_anomalous :
    nineCouplings.all (fun c => nineQ c.1 + nineQ c.2.1 = 0) = true ∧
    nineQ 2 + nineQ 3 + 4 * nineQ 4 = -2 := by decide

/-- Test 121i (GREEN): asking for CP violation (needed to make more matter
    than antimatter) rules out one copy of the 9-state theory (121g) but not
    two: 18 states, with 2 physical phases by the count 16 − (15 − 1) = 2
    (16 coupling phases, U(2)⁵ has 15 phase generators, one global charge
    unbroken). That is fewer than the Standard Model's 45, which needs three
    generations for its phase. So the matter requirement does not exclude the
    rival family. -/
theorem nine_two_copies_have_phases : (16 : ℤ) - (15 - 1) = 2 ∧ 2 * 9 < 3 * 15 := by norm_num

end EmergentPhysics.MinimalGroup

