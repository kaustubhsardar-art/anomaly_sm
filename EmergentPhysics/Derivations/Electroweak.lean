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

/-- Test 130 (GREEN): the Weinberg operator LLHH has hypercharge zero, so it is
    allowed and gives neutrinos a Majorana mass after the Higgs takes its value. -/
theorem weinberg_neutral : (-1/2 : ℚ) + (-1/2) + 1/2 + 1/2 = 0 := by norm_num
/-- Test 130b (GREEN): a bare νν mass has hypercharge −1, so it is forbidden;
    the mass must come through the Higgs. -/
theorem bare_majorana_forbidden : (-1/2 : ℚ) + (-1/2) ≠ 0 := by norm_num

/-- The Standard Model's left-handed fermions: name, 6Y, colour (1 triplet,
    −1 antitriplet, 0 singlet). -/
def fermions : List (String × ℤ × ℤ) :=
  [("Q", 1, 1), ("uc", -4, -1), ("dc", 2, -1), ("L", -3, 0), ("ec", 6, 0)]

/-- A fermion pair can join two Higgs fields into a dimension-5 singlet: colour
    singlet and 6Y in {−6, 0, 6}. -/
def pairOK (a b : String × ℤ × ℤ) : Bool :=
  (a.2.2 + b.2.2 == 0) && (a.2.2 == 0 || a.2.2 != b.2.2) &&
  (a.2.1 + b.2.1 == 6 || a.2.1 + b.2.1 == -6 || a.2.1 + b.2.1 == 0)

/-- All unordered pairs of the five fermion fields. -/
def allPairs : List ((String × ℤ × ℤ) × (String × ℤ × ℤ)) :=
  (List.range 5).flatMap fun i => (List.range 5).filterMap fun j =>
    if i ≤ j then some (fermions[i]!, fermions[j]!) else none

/-- Test 130c (GREEN): of all 15 fermion pairs, only LL passes. So LLHH, the
    Weinberg operator, is the unique dimension-5 term, and the Majorana
    prediction no longer cites Weinberg. The check uses hypercharge and colour;
    SU(2) and Lorentz index structure are not checked here. -/
theorem weinberg_unique :
    (allPairs.filter fun p => pairOK p.1 p.2).map (fun p => (p.1.1, p.2.1)) = [("L", "L")] := by
  decide

end EmergentPhysics.Electroweak
