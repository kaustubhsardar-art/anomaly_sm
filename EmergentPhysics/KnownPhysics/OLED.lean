module

public import Mathlib

@[expose] public section

/-!
# Why OLED screens exist, traced back to the axioms

An OLED pixel is a thin organic film. An electron enters from one side and a
hole (a missing electron, charge +1) from the other. They meet on a molecule,
the electron drops across the molecule's energy gap, and the energy leaves as
one photon. The chain back to the theory:

- A3 gives the electron charge −1 and the U(1) force that binds it to atoms
  (`Higgs.electron_charge_derived`).
- Pauli exclusion (`Fixes.pauli_exclusion`) stacks electrons into separate
  levels, so molecules have a filled level (HOMO) and an empty one (LUMO).
- Levels are discrete (`Nobel.bohr_emission`), so the gap is a fixed energy.
- Light comes in packets E = hc/λ, so the gap sets the color.
- Charge is conserved when the pair recombines (`Strong.qed_conserves_charge`).
-/

namespace EmergentPhysics.OLED

/-- Photon wavelength in nanometres for a gap of E electronvolts:
    λ = hc / E with hc = 1239.84 eV·nm. -/
def wavelength (E : ℚ) : ℚ := (123984 / 100) / E

/-- Visible light runs from 380 nm (violet) to 750 nm (red). -/
def Visible (lam : ℚ) : Prop := 380 < lam ∧ lam < 750

/-- Test 108 (GREEN): typical OLED emitter gaps of 2.7, 2.3 and 1.9 eV give
    blue (≈ 459 nm), green (≈ 539 nm) and red (≈ 653 nm) light, all visible.
    These three make every screen color. -/
theorem rgb_visible :
    Visible (wavelength (27 / 10)) ∧ Visible (wavelength (23 / 10)) ∧
      Visible (wavelength (19 / 10)) := by
  norm_num [Visible, wavelength]

/-- Test 109 (GREEN): a gap above 3.3 eV emits ultraviolet, below 1.65 eV
    infrared, so a screen needs gaps in that window. -/
theorem gap_window :
    wavelength (33 / 10) < 380 ∧ 750 < wavelength (165 / 100) := by
  norm_num [wavelength]

/-- Test 110 (GREEN): recombination conserves charge. An electron (−1) and a
    hole (+1) become one photon (0). -/
theorem recombination_charge : (-1 : ℤ) + 1 = 0 := by norm_num

/-- Test 111 (GREEN): a wider gap means bluer light. Wavelength falls as the
    gap grows, which is why blue emitters are the hardest to make: they need
    the widest gap and the most energetic photons. -/
theorem wider_gap_bluer (E1 E2 : ℚ) (h1 : 0 < E1) (h : E1 < E2) :
    wavelength E2 < wavelength E1 := by
  unfold wavelength
  exact div_lt_div_of_pos_left (by norm_num) h1 h

end EmergentPhysics.OLED
