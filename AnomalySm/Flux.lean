module

public import Mathlib

@[expose] public section

/-!
# TDD tests 14–24: flux on the lattice

`J a b` is the charge that flows from cell `a` into cell `b` in one tick.
-/

namespace AnomalySm.Flux

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- What leaves `a` arrives at `b`. -/
def Antisymm (J : α → α → ℤ) : Prop := ∀ a b, J a b = -J b a

/-- Net charge flowing into cell `c`. -/
def netIn (J : α → α → ℤ) (c : α) : ℤ := ∑ c', J c' c

/-- One tick of charge transport. -/
def step (ρ : α → ℤ) (J : α → α → ℤ) : α → ℤ := fun c => ρ c + netIn J c

def total (ρ : α → ℤ) : ℤ := ∑ c, ρ c

omit [Fintype α] [DecidableEq α] in
/-- Test 14 (GREEN): no cell sends charge to itself. -/
theorem self_flux_zero {J : α → α → ℤ} (hJ : Antisymm J) (a : α) : J a a = 0 := by
  have := hJ a a; omega

omit [Fintype α] [DecidableEq α] in
/-- Internal flux inside any region cancels. -/
theorem internal_cancels {J : α → α → ℤ} (hJ : Antisymm J) (A : Finset α) :
    ∑ c ∈ A, ∑ c' ∈ A, J c' c = 0 := by
  have h1 : ∑ c ∈ A, ∑ c' ∈ A, J c' c = ∑ c ∈ A, ∑ c' ∈ A, J c c' := Finset.sum_comm
  have h2 : ∑ c ∈ A, ∑ c' ∈ A, J c c' = -∑ c ∈ A, ∑ c' ∈ A, J c' c := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c' _ => hJ c c'
  linarith

/-- Test 15 (GREEN): discrete divergence theorem. The charge gained by a
    region equals the flux through its boundary. -/
theorem gauss_region {J : α → α → ℤ} (hJ : Antisymm J) (A : Finset α) :
    ∑ c ∈ A, netIn J c = ∑ c ∈ A, ∑ c' ∈ Aᶜ, J c' c := by
  calc ∑ c ∈ A, netIn J c
      = ∑ c ∈ A, (∑ c' ∈ A, J c' c + ∑ c' ∈ Aᶜ, J c' c) := by
        refine sum_congr rfl fun c _ => ?_
        exact (sum_add_sum_compl A _).symm
    _ = _ := by rw [sum_add_distrib, internal_cancels hJ, zero_add]

/-- Test 16 (GREEN): total divergence is zero (Kirchhoff's current law). -/
theorem netIn_sum_zero {J : α → α → ℤ} (hJ : Antisymm J) : ∑ c, netIn J c = 0 := by
  have := gauss_region hJ univ
  simpa using this

/-- Test 17 (GREEN): one tick conserves total charge. -/
theorem step_conserves {J : α → α → ℤ} (hJ : Antisymm J) (ρ : α → ℤ) :
    total (step ρ J) = total ρ := by
  unfold total step
  rw [sum_add_distrib, netIn_sum_zero hJ, add_zero]

/-- Many ticks with a different flux each tick. -/
def run (ρ : α → ℤ) (Js : ℕ → α → α → ℤ) : ℕ → α → ℤ
  | 0     => ρ
  | n + 1 => step (run ρ Js n) (Js n)

/-- Test 18 (GREEN): conservation holds for any number of ticks. -/
theorem run_conserves (ρ : α → ℤ) (Js : ℕ → α → α → ℤ)
    (hJ : ∀ n, Antisymm (Js n)) (n : ℕ) : total (run ρ Js n) = total ρ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run]; rw [step_conserves (hJ n), ih]

omit [DecidableEq α] in
/-- Test 19 (GREEN): zero flux changes nothing. -/
theorem zero_flux (ρ : α → ℤ) : step ρ (fun _ _ => 0) = ρ := by
  funext c; simp [step, netIn]

omit [DecidableEq α] in
/-- Test 20 (GREEN): superposition. Two physical fluxes add to a physical flux,
    and their inflows add. -/
theorem superposition {J1 J2 : α → α → ℤ} (h1 : Antisymm J1) (h2 : Antisymm J2) :
    Antisymm (fun a b => J1 a b + J2 a b) ∧
      ∀ c, netIn (fun a b => J1 a b + J2 a b) c = netIn J1 c + netIn J2 c := by
  refine ⟨fun a b => ?_, fun c => ?_⟩
  · show J1 a b + J2 a b = -(J1 b a + J2 b a)
    rw [h1 a b, h2 a b]; ring
  · simp [netIn, sum_add_distrib]

omit [DecidableEq α] in
/-- Test 21 (GREEN): time reversal. Running the reversed flux undoes a tick. -/
theorem time_reversal (ρ : α → ℤ) (J : α → α → ℤ) :
    step (step ρ J) (fun a b => -J a b) = ρ := by
  funext c; simp [step, netIn, sum_neg_distrib]

/-- Test 22 (GREEN): a sealed region (nothing crosses its boundary) keeps its charge. -/
theorem sealed_region {J : α → α → ℤ} (hJ : Antisymm J) (ρ : α → ℤ) (A : Finset α)
    (hseal : ∀ c ∈ A, ∀ c' ∈ Aᶜ, J c' c = 0) :
    ∑ c ∈ A, step ρ J c = ∑ c ∈ A, ρ c := by
  simp only [step, sum_add_distrib]
  rw [gauss_region hJ A]
  simp [sum_eq_zero fun c hc => sum_eq_zero fun c' hc' => hseal c hc c' hc']

omit [DecidableEq α] in
/-- Test 23 (GREEN): locality. If flux runs only along links, a cell with no
    links keeps its charge. -/
theorem isolated_cell (adj : α → α → Prop) {J : α → α → ℤ} (ρ : α → ℤ) (c : α)
    (hloc : ∀ a b, J a b ≠ 0 → adj a b) (hiso : ∀ c', ¬ adj c' c) :
    step ρ J c = ρ c := by
  have h : netIn J c = 0 :=
    sum_eq_zero fun c' _ => by
      by_contra hne
      exact hiso c' (hloc c' c hne)
  simp [step, h]

/-- Superseded by 24b: antisymmetry alone keeps charge non-negative.
    Counterexample: one unit pulled out of an empty cell. -/
def pull : Fin 2 → Fin 2 → ℤ := fun a b =>
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

theorem nonneg_fails :
    ¬ ∀ (ρ : Fin 2 → ℤ) (J : Fin 2 → Fin 2 → ℤ), Antisymm J →
      (∀ c, 0 ≤ ρ c) → ∀ c, 0 ≤ step ρ J c := by
  intro h
  have := h (fun _ => 0) pull (by unfold Antisymm pull; decide) (fun _ => le_refl 0) 0
  revert this
  decide

omit [DecidableEq α] in
/-- Test 24b (GREEN): if no cell sends out more than it holds, charge stays ≥ 0. -/
theorem nonneg_preserved {J : α → α → ℤ} (hJ : Antisymm J) (ρ : α → ℤ)
    (hout : ∀ c, ∑ c', max (J c c') 0 ≤ ρ c) (c : α) : 0 ≤ step ρ J c := by
  have e : netIn J c = -∑ c', J c c' := by
    unfold netIn
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c' _ => hJ c' c
  have le : ∑ c', J c c' ≤ ∑ c', max (J c c') 0 :=
    sum_le_sum fun c' _ => le_max_left _ _
  have := hout c
  simp only [step, e]
  linarith

end AnomalySm.Flux
