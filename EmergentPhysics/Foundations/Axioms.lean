module

public import Mathlib
public import EmergentPhysics.Foundations.Entropy
public import EmergentPhysics.Foundations.Flux

@[expose] public section

/-!
# Theory v7: three axioms, the other rules emerge

A1 Locality: cells on a graph; each tick a cell updates from its neighbors.
A2 Finite capacity: each cell is a qubit, so it holds at most one bit of
   entanglement.
A3 Consistency and minimality: an anomaly-free gauge theory, masses from one
   Higgs, a neutral vacuum, and the smallest consistent content.
A4 Cell algebra (assumed, v14): each cell's internal algebra is
   ℂ ⊕ ℍ ⊕ M₃(ℂ). The gauge group U(1) × SU(2) × U(3) and the force-carrier
   count (C3, C7, R3) follow from A1 to A3 plus A4, not from A1 to A3 alone.

This file derives old rule 5 (monogamy) from A2 and old rule 6 (flux) from A1.
Old rule 2 (bridges cannot signal) follows from A1 in `Coupling.bob_cannot_signal`.
-/

namespace EmergentPhysics.Axioms

open EmergentPhysics.Entropy Finset

/-! ## Old rule 5 emerges from A2 -/

section capacity
variable {α : Type*} [DecidableEq α]

/-- Test 94 (GREEN): A2 ⇒ monogamy. If every qubit holds at most one bit
    (S({c}) ≤ 1) and no bridge joins a cell to itself, then each cell is the
    end of at most one bridge. -/
theorem monogamy_from_capacity (bridges : Finset (α × α))
    (hno : ∀ e ∈ bridges, e.1 ≠ e.2) (hcap : ∀ c, S bridges {c} ≤ 1) :
    Monogamous bridges := by
  intro c
  refine le_trans (card_le_card ?_) (hcap c)
  intro e he
  simp only [mem_filter] at he ⊢
  obtain ⟨hb, hc⟩ := he
  refine ⟨hb, ?_⟩
  have hne := hno e hb
  simp only [Crosses, mem_singleton]
  rcases hc with h | h
  · exact Or.inl ⟨h, fun h2 => hne (h.trans h2.symm)⟩
  · exact Or.inr ⟨h, fun h2 => hne (h2.trans h.symm)⟩

/-- Test 95 (GREEN): monogamy and A2 are equivalent, so rule 5 adds nothing
    beyond A2: rule 5 is a reformulation of A2, not a separate result. -/
theorem capacity_iff_monogamy (bridges : Finset (α × α))
    (hno : ∀ e ∈ bridges, e.1 ≠ e.2) :
    (∀ c, S bridges {c} ≤ 1) ↔ Monogamous bridges :=
  ⟨monogamy_from_capacity bridges hno, v3_qubit_bound bridges⟩

end capacity

/-! ## Old rule 6 emerges from A1

Under locality, the only way charge can move is by transfers between
neighboring cells. A transfer T a b ≥ 0 is the amount cell a hands to b in one
tick, out of what a holds. The flux is the net transfer. -/

section transfers
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Net flux from transfers. -/
def ofTransfers (T : α → α → ℤ) : α → α → ℤ := fun a b => T a b - T b a

omit [Fintype α] [DecidableEq α] in
/-- Test 96 (GREEN): net transfers are automatically antisymmetric. -/
theorem transfers_antisymm (T : α → α → ℤ) : Flux.Antisymm (ofTransfers T) := by
  intro a b; unfold ofTransfers; ring

omit [Fintype α] [DecidableEq α] in
/-- Test 97 (GREEN): if transfers run only along links, so does the flux. -/
theorem transfers_local (adj : α → α → Prop) (T : α → α → ℤ)
    (hloc : ∀ a b, T a b ≠ 0 → adj a b) (hsym : ∀ a b, adj a b → adj b a) :
    ∀ a b, ofTransfers T a b ≠ 0 → adj a b := by
  intro a b h
  by_contra hn
  have h1 : T a b = 0 := by by_contra h'; exact hn (hloc a b h')
  have h2 : T b a = 0 := by by_contra h'; exact hn (hsym _ _ (hloc b a h'))
  exact h (by unfold ofTransfers; rw [h1, h2]; ring)

omit [DecidableEq α] in
/-- Test 98 (GREEN): a cell cannot hand out more than it holds, so the flux
    satisfies rule 6's outflow bound. -/
theorem transfers_outflow (T : α → α → ℤ) (ρ : α → ℤ) (hT : ∀ a b, 0 ≤ T a b)
    (hbudget : ∀ a, ∑ b, T a b ≤ ρ a) :
    ∀ a, ∑ b, max (ofTransfers T a b) 0 ≤ ρ a := fun a =>
  le_trans (sum_le_sum fun b _ =>
    max_le (by unfold ofTransfers; linarith [hT b a]) (hT a b)) (hbudget a)

/-- Test 99 (GREEN): everything rule 6 gave, from A1 alone: the count of each
    kind of particle is conserved and never negative. Charge is the plus count
    minus the minus count, so it is conserved too and can be negative. -/
theorem rule6_emerges (T : α → α → ℤ) (ρ : α → ℤ) (hT : ∀ a b, 0 ≤ T a b)
    (hbudget : ∀ a, ∑ b, T a b ≤ ρ a) :
    Flux.total (Flux.step ρ (ofTransfers T)) = Flux.total ρ ∧
      ∀ c, 0 ≤ Flux.step ρ (ofTransfers T) c :=
  ⟨Flux.step_conserves (transfers_antisymm T) ρ,
    Flux.nonneg_preserved (transfers_antisymm T) ρ (transfers_outflow T ρ hT hbudget)⟩

end transfers

/-- Test 95b (GREEN): monogamy with shared entanglement. A cell's entanglement
    weights with the other cells are non-negative and, by A2, add up to at most
    one bit. They can be split between several cells, but if one partner takes
    the full bit, every other partner gets nothing. -/
theorem fractional_monogamy {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hcap : ∑ e, w e ≤ 1) (d : ι) (hd : w d = 1) :
    ∀ e, e ≠ d → w e = 0 := by
  intro e he
  have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ d)
  have hle : w e ≤ ∑ x ∈ Finset.univ.erase d, w x :=
    Finset.single_le_sum (fun x _ => hw x) (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
  linarith [hw e]

end EmergentPhysics.Axioms
