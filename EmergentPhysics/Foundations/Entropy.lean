module

public import Mathlib.Tactic

@[expose] public section

/-!
# TDD tests 5–7: entanglement entropy from ER bridges

Ryu–Takayanagi analogue: the entropy of a region `A` is the number of
ER bridges that cross its boundary (one end inside, one outside).
-/

namespace EmergentPhysics.Entropy

variable {α : Type*} [DecidableEq α]

/-- A bridge crosses `A` when exactly one end lies in `A`. -/
def Crosses (A : Finset α) (e : α × α) : Prop :=
  (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)

instance (A : Finset α) : DecidablePred (Crosses A) :=
  fun _ => by unfold Crosses; infer_instance

/-- Entropy of region `A` = number of bridges crossing its boundary. -/
def S (bridges : Finset (α × α)) (A : Finset α) : ℕ :=
  (bridges.filter (Crosses A)).card

/-- Test 5 (GREEN): pure global state ⇒ S(A) = S(Aᶜ). -/
theorem S_compl [Fintype α] (bridges : Finset (α × α)) (A : Finset α) :
    S bridges Aᶜ = S bridges A := by
  unfold S
  congr 1
  apply Finset.filter_congr
  intro e _
  simp only [Crosses, Finset.mem_compl]
  tauto

/-- Test 6 (GREEN): subadditivity, S(A ∪ B) ≤ S(A) + S(B). -/
theorem S_subadditive (bridges : Finset (α × α)) (A B : Finset α) :
    S bridges (A ∪ B) ≤ S bridges A + S bridges B := by
  unfold S
  calc (bridges.filter (Crosses (A ∪ B))).card
      ≤ (bridges.filter (Crosses A) ∪ bridges.filter (Crosses B)).card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, Finset.mem_union, Crosses] at he ⊢
        tauto
    _ ≤ _ := Finset.card_union_le _ _

/-- Test 6b (GREEN): the empty region carries no entropy. -/
theorem S_empty (bridges : Finset (α × α)) : S bridges ∅ = 0 := by
  simp [S, Crosses]

/-! ## Monogamy

Cells are qubits, so one cell holds at most one bit of entanglement:
`S {c} ≤ 1`.

Theory v2 (any bridge graph). SUPERSEDED by v3: one cell bridged to two partners. -/

theorem v2_monogamy_fails :
    ¬ ∀ (bridges : Finset (Fin 3 × Fin 3)) (c : Fin 3), S bridges {c} ≤ 1 := by
  intro h
  have := h {(0, 1), (0, 2)} 0
  revert this
  decide

/-- Theory v3: monogamous bridges, each cell is an end of at most one bridge. -/
def Monogamous (bridges : Finset (α × α)) : Prop :=
  ∀ c, (bridges.filter (fun e => e.1 = c ∨ e.2 = c)).card ≤ 1

/-- Test 7 (GREEN): monogamy ⇒ every qubit carries at most one bit. -/
theorem v3_qubit_bound (bridges : Finset (α × α)) (h : Monogamous bridges)
    (c : α) : S bridges {c} ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (h c)
  intro e he
  simp only [Finset.mem_filter, Crosses, Finset.mem_singleton] at he ⊢
  tauto

end EmergentPhysics.Entropy
