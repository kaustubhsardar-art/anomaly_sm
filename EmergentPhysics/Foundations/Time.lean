module

public import Mathlib
public import EmergentPhysics.Foundations.Substrate

@[expose] public section

/-!
# What time is: causal order, not a global clock

A global tick would mean one universal "now", which relativity rules out.
Here time is the order of local update events: one cell updating from its
neighbors. The synchronous `Dyn.evolve` is bookkeeping; this file shows the
order of events outside each other's reach makes no physical difference.
-/

namespace EmergentPhysics.Time

open EmergentPhysics.Emergent

variable {S : Substrate} {V : Type} [DecidableEq S.Cell]

/-- One local event: cell `c` updates from its neighbors, nothing else changes. -/
def event (D : Dyn S V) (c : S.Cell) (s : S.Cell → V) : S.Cell → V :=
  Function.update s c (D.rule c s)

/-- Test 100 (GREEN): no universal "now". Two events at cells that do not read
    each other happen in either order with the same result, so asking which
    came first has no physical answer. -/
theorem spacelike_events_commute (D : Dyn S V) (a b : S.Cell) (hab : a ≠ b)
    (ha : b ∉ S.dependsOn a) (hb : a ∉ S.dependsOn b) (s : S.Cell → V) :
    event D a (event D b s) = event D b (event D a s) := by
  have e1 : D.rule a (event D b s) = D.rule a s :=
    D.respects a _ _ fun c' hc' => by
      have hne : c' ≠ b := fun h => ha (h ▸ hc')
      simp [event, Function.update_of_ne hne]
  have e2 : D.rule b (event D a s) = D.rule b s :=
    D.respects b _ _ fun c' hc' => by
      have hne : c' ≠ a := fun h => hb (h ▸ hc')
      simp [event, Function.update_of_ne hne]
  funext x
  by_cases hxa : x = a
  · subst hxa
    simp [event, Function.update_of_ne hab]
    exact e1
  · by_cases hxb : x = b
    · subst hxb
      simp [event, Function.update_of_ne (Ne.symm hab)]
      exact e2.symm
    · simp [event, Function.update_of_ne hxa, Function.update_of_ne hxb]

/-- Test 101 (GREEN): but order matters for causally connected events. If
    cell b reads a, then "a then b" can differ from "b then a". Example: two
    cells, b copies a, a flips. -/
abbrev flipCopy : Substrate where
  Cell      := Bool
  adj       := fun x y => x ≠ y
  dependsOn := fun c => if c then {true, false} else {false}

def flipCopyDyn : Dyn flipCopy Bool where
  rule     := fun c s => if c then s false else !s false
  respects := fun c s s' h => by
    cases c
    · simp [h false (by simp [flipCopy])]
    · simp [h false (by simp [flipCopy])]

theorem timelike_events_order_matters :
    event flipCopyDyn false (event flipCopyDyn true (fun _ => false)) ≠
      event flipCopyDyn true (event flipCopyDyn false (fun _ => false)) := by
  intro h
  have := congrFun h true
  simp [event, flipCopyDyn, Function.update] at this

end EmergentPhysics.Time
