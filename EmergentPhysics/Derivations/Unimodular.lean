module

public import Mathlib

@[expose] public section

/-!
# Why SU(3) and not U(3)

The cell algebra ℂ ⊕ ℍ ⊕ M₃(ℂ) (A4) has symmetry group U(1) × SU(2) × U(3)
(C3). That is one U(1) too many for the Standard Model. Connes' approach removes
it by imposing unimodularity. Here it is removed by rule 3 instead.

Any extra abelian charge acting on one minimal generation is a combination
a·Y + b·B + c·L of hypercharge, baryon number and lepton number. Requiring the
mixed SU(2)²–U(1) and gravitational anomalies to vanish forces b = c = 0, so the
only consistent U(1) is hypercharge itself. With a right-handed neutrino added,
B − L would also survive; minimality adds none.
-/

namespace EmergentPhysics.Unimodular

/-- Test 115 (GREEN): with one minimal generation of left-handed Weyl fermions
(Q with 6 states, u^c and d^c with 3, L with 2, e^c with 1), a U(1) charge
a·Y + b·B + c·L is free of the SU(2)² and gravitational anomalies only if
b = c = 0. So rule 3 removes the extra U(1) in U(3), and the gauge group is
U(1)_Y × SU(2) × SU(3). This replaces the unimodularity assumption. It does
assume that any extra U(1) acts as a combination of Y, B and L. -/
theorem only_hypercharge (a b c : ℚ)
    (hSU2 : 3 * (a / 6 + b / 3) + (-a / 2 + c) = 0)
    (hgrav : 6 * (a / 6 + b / 3) + 3 * (-2 * a / 3 - b / 3) + 3 * (a / 3 - b / 3)
      + 2 * (-a / 2 + c) + (a - c) = 0) :
    b = 0 ∧ c = 0 := by
  constructor <;> linarith

/-- Test 115b (GREEN): the converse check. Pure hypercharge (b = c = 0) passes
both anomaly conditions for every a, so the survivor is not ruled out too. -/
theorem hypercharge_survives (a : ℚ) :
    3 * (a / 6 + 0 / 3) + (-a / 2 + 0) = 0 ∧
    6 * (a / 6 + 0 / 3) + 3 * (-2 * a / 3 - 0 / 3) + 3 * (a / 3 - 0 / 3)
      + 2 * (-a / 2 + 0) + (a - 0) = 0 := by
  constructor <;> ring

end EmergentPhysics.Unimodular
