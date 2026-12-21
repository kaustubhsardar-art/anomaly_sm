module

public import Mathlib

@[expose] public section

/-!
# Electroweak masses from the chosen gauge group

Once rule 3 picks U(1) × SU(2) × SU(3) and one Higgs doublet, the gauge boson
masses follow. The couplings g, g' and v are inputs, not derived.
-/

namespace EmergentPhysics.Electroweak

/-- Test 129 (GREEN): after the Higgs takes value v, the neutral gauge bosons
    have mass matrix (v²/4)[[g², −gg'], [−gg', g'²]]. Its determinant is zero, so
    one combination stays massless: the photon. -/
theorem photon_massless (g g' v : ℝ) :
    (g ^ 2 * v ^ 2 / 4) * (g' ^ 2 * v ^ 2 / 4) - (-(g * g') * v ^ 2 / 4) ^ 2 = 0 := by ring

/-- Test 129b (GREEN): the other eigenvalue is the trace, m_Z² = (g² + g'²)v²/4. -/
theorem z_mass (g g' v : ℝ) :
    let a := g ^ 2 * v ^ 2 / 4; let d := g' ^ 2 * v ^ 2 / 4
    a + d = (g ^ 2 + g' ^ 2) * v ^ 2 / 4 := by intro a d; simp only [a, d]; ring

/-- Test 129c (GREEN): with m_W² = g²v²/4, m_W²/m_Z² = g²/(g² + g'²) = cos²θ_W.
    Measured on shell: (80.37/91.19)² ≈ 0.777. -/
theorem w_over_z (g g' v : ℝ) (hg : 0 < g ^ 2 + g' ^ 2) (hv : v ≠ 0) :
    (g ^ 2 * v ^ 2 / 4) / ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) = g ^ 2 / (g ^ 2 + g' ^ 2) := by
  have : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  field_simp

end EmergentPhysics.Electroweak
