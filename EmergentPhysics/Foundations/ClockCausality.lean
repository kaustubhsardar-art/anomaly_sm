module

public import Mathlib
public import EmergentPhysics.Foundations.Substrate
public import EmergentPhysics.Foundations.Clock

@[expose] public section

/-!
# The step is a clock reading, not a global time

The cell rule is phrased per step, which looks like an external clock. Here the
step is put inside the timeless state: the whole configuration of cells is the
system, the step map is the law U of a Page–Wootters `Timeless` pattern, and the
"step number" is just the reading of the clock subsystem. Causality then holds
relative to that clock, with no external time anywhere.

What stays open: different choices of clock subsystem give different slicings,
and showing that they agree, as relativity requires, is not done.
-/

namespace EmergentPhysics.ClockCausality

open EmergentPhysics.Emergent EmergentPhysics.Clock

/-- The cell dynamics as one law on whole configurations. -/
def law {S : Substrate} {V : Type} (D : Dyn S V) : (S.Cell → V) → (S.Cell → V) :=
  fun s c => D.rule c s

theorem iterate_law {S : Substrate} {V : Type} (D : Dyn S V) (k : ℕ) (s : S.Cell → V) :
    (law D)^[k] s = D.evolve k s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Test 120 (GREEN): causality relative to an internal clock. In a timeless
    universe whose law is the cell dynamics, the state a cell shows at clock
    reading k depends only on the reading-0 state inside its light cone. The
    step count is the clock reading; no external time is used. -/
theorem causality_relative_to_clock {S : Substrate} {V : Type} (D : Dyn S V)
    (W : Timeless (S.Cell → V)) (hW : W.U = law D)
    (f g : ℕ → S.Cell → V) (hf : Conditional W f)
    (W' : Timeless (S.Cell → V)) (hW' : W'.U = law D) (hg : Conditional W' g)
    (k : ℕ) (c : S.Cell) (h : ∀ c' ∈ influence S k c, f 0 c' = g 0 c') :
    f k c = g k c := by
  rw [history_from_start W f hf k, history_from_start W' g hg k, hW, hW',
    iterate_law, iterate_law]
  exact causality D k c _ _ h

end EmergentPhysics.ClockCausality
