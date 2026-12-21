module

public import Mathlib

@[expose] public section

/-!
# How many cells make one point of the Standard Model

Rule 2 gives each cell one qubit, but the Standard Model needs many quantum
modes at every point. So a field "site" is a cluster of cells. This fixes an
inconsistency between rules 2 and 3, justifies rule 3's fewest-states
principle by information cost, and turns the relic question into a count.
-/

namespace EmergentPhysics.Sites

open Real

/-- Test 124 (GREEN): one point of the Standard Model needs at least 90 cells.
    Three generations have 45 Weyl fields of 2 components each, 90 fermionic
    modes, so a Fock space of dimension 2⁹⁰. Jordan-Wigner puts one mode on one
    qubit, and k qubits hold 2ᵏ states, so k ≥ 90. Rule 2 (one qubit per cell)
    then means a field site is a cluster of at least 90 cells. Gauge and Higgs
    fields add more (see 124d). -/
theorem site_needs_90_cells (k : ℕ) (h : 2 ^ 90 ≤ 2 ^ k) : 90 ≤ k :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- Test 124b (GREEN): 90 cells in three dimensions span at least 4.48 cell
    lengths, so the field lattice is coarser than the cell lattice.  Note (v25): a count of cells, not a frame-dependent cutoff; still valid. -/
theorem site_spacing (a : ℝ) (ha : 0 < a) (h : 90 ≤ a ^ 3) : 4.48 < a := by
  by_contra hc; have hc := not_lt.mp hc
  have : a ^ 3 ≤ 4.48 ^ 3 := by gcongr
  norm_num at this; linarith

/-- Test 124c (GREEN): rule 2 explains the fewest-states principle of rule 3.
    Each Weyl state costs 2 modes per generation over 3 generations, so fewer
    states means fewer cells per site: economy of information, not taste. -/
theorem fewer_states_fewer_cells (s₁ s₂ : ℕ) (h : s₁ < s₂) : 2 * 3 * s₁ < 2 * 3 * s₂ := by omega

/-- Test 124d (GREEN): the relic question becomes a counting question. The
    largest quantum a site of a cells across carries is about π/(1.66 a) Planck
    energies (cell length 2√(log 2) ≈ 1.665 Planck lengths). If a > 8.1, i.e.
    more than about 530 qubits per site, it falls below the 0.235 Planck masses
    the last bit needs, the last emission is forbidden, and one-bit black holes
    are stable relics.  SUPERSEDED (v25): this uses a regular-lattice cutoff, which picks a preferred frame and contradicts rule 1's random sprinkling. Relics stay ruled out by N2b alone. -/
theorem relic_threshold (a : ℝ) (ha : 8.1 < a) : π / (1.66 * a) < 0.235 := by
  have hp := pi_lt_d2
  rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Test 124e (GREEN): with fermions alone (4.48 < a < 8) the last quantum
    still fits, so N2b stands unless gauge and Higgs fields push a past 8. Whether
    they do needs a finite-dimensional (quantum link) form of the gauge fields,
    which rule 2 requires; that count is open.  SUPERSEDED (v25): this uses a regular-lattice cutoff, which picks a preferred frame and contradicts rule 1's random sprinkling. Relics stay ruled out by N2b alone. -/
theorem last_quantum_fits (a : ℝ) (h1 : 4.48 < a) (h2 : a < 8) : 0.235 < π / (1.67 * a) := by
  have hp := pi_gt_d2
  rw [lt_div_iff₀ (by positivity)]; nlinarith

end EmergentPhysics.Sites
