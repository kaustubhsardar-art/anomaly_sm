module

public import Mathlib

@[expose] public section

/-!
# Time is emergent: dynamics from a timeless state (Page–Wootters)

Nothing here moves. The universe is one static set `R` of correlations
between a clock reading k and a system state s. It obeys one static
constraint: if (k, s) is in R then so is (k + 1, U s). Time and change are
what this frozen pattern looks like to an observer who reads the clock.
-/

namespace EmergentPhysics.Clock

variable {S : Type*}

/-- A timeless universe: a static correlation between clock readings and
    system states, invariant under one joint shift. -/
structure Timeless (S : Type*) where
  R      : ℕ → S → Prop
  U      : S → S
  shift  : ∀ k s, R k s → R (k + 1) (U s)
  unique : ∀ k s s', R k s → R k s' → s = s'

/-- What the system looks like when the clock reads k. -/
def Conditional (W : Timeless S) (f : ℕ → S) : Prop := ∀ k, W.R k (f k)

/-- Test 112 (GREEN): time evolution emerges. Relative to the clock, the
    system obeys the law f(k + 1) = U f(k), even though the universe as a
    whole never changes. -/
theorem evolution_emerges (W : Timeless S) (f : ℕ → S) (hf : Conditional W f) (k : ℕ) :
    f (k + 1) = W.U (f k) :=
  W.unique (k + 1) _ _ (hf (k + 1)) (W.shift k (f k) (hf k))

/-- Test 113 (GREEN): the whole history follows from one reading:
    f(k) = Uᵏ f(0). -/
theorem history_from_start (W : Timeless S) (f : ℕ → S) (hf : Conditional W f) (k : ℕ) :
    f k = W.U^[k] (f 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [evolution_emerges W f hf k, ih, Function.iterate_succ_apply']

/-- Test 114 (GREEN): the timeless universe exists for any law U and any
    start: the pattern {(k, Uᵏ s₀)} satisfies the static constraint. -/
theorem timeless_exists (U : S → S) (s0 : S) :
    ∃ W : Timeless S, W.U = U ∧ Conditional W (fun k => U^[k] s0) := by
  refine ⟨⟨fun k s => s = U^[k] s0, U, ?_, ?_⟩, rfl, fun k => rfl⟩
  · intro k s h; subst h; rw [Function.iterate_succ_apply']
  · intro k s s' h h'; rw [h, h']

end EmergentPhysics.Clock
