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

end EmergentPhysics.MinimalGroup
