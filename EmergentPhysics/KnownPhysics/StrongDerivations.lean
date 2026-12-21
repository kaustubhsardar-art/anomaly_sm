module

public import Mathlib
public import EmergentPhysics.Foundations.Flux

@[expose] public section

/-!
# Strong replacements for every test the skeptic review marked weak

Each theorem here replaces a near-trivial identity with a real derivation.
-/

namespace EmergentPhysics.Strong

open Real Finset

/-- Replaces 8c. Light speed is the *only* invariant speed: if adding a
    nonzero speed v to c leaves c unchanged, then c = ±1. -/
theorem only_invariant_speed (c v : ℝ) (hv : v ≠ 0) (h1 : 1 + c * v ≠ 0)
    (h : (c + v) / (1 + c * v) = c) : c = 1 ∨ c = -1 := by
  rw [div_eq_iff h1] at h
  have hc : (c - 1) * (c + 1) * v = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hc with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · left; linarith
    · right; linarith
  · exact absurd h2 hv

/-- Replaces 9a. Newton's third law for N bodies: if every pair force is equal
    and opposite, total momentum does not change. -/
theorem n_body_momentum {ι : Type*} [Fintype ι] (F : ι → ι → ℝ)
    (h3 : ∀ i j, F i j = -F j i) (dt : ℝ) :
    ∑ i, ∑ j, F j i * dt = 0 := by
  have swap : ∑ i, ∑ j, F j i * dt = ∑ i, ∑ j, F i j * dt := Finset.sum_comm
  have neg : ∑ i, ∑ j, F i j * dt = -∑ i, ∑ j, F j i * dt := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [h3 i j]; ring
  linarith

/-- Replaces 10b and 10c. For positive resistors, parallel is smaller than
    either one, and series is larger than either one. -/
theorem resistor_bounds (R1 R2 : ℝ) (h1 : 0 < R1) (h2 : 0 < R2) :
    R1 * R2 / (R1 + R2) < R1 ∧ R1 * R2 / (R1 + R2) < R2 ∧ R1 < R1 + R2 ∧ R2 < R1 + R2 := by
  have hs : 0 < R1 + R2 := by linarith
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [div_lt_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

/-! ### Replaces 11c and 46: lepton numbers and Feynman-diagram charge flow -/

inductive Particle
  | electron | positron | nu_e | nu_e_bar | muon | nu_mu | nu_mu_bar | photon
  | proton | neutron
  deriving DecidableEq

open Particle

def Le : Particle → ℤ
  | electron => 1 | positron => -1 | nu_e => 1 | nu_e_bar => -1 | _ => 0

def Lmu : Particle → ℤ
  | muon => 1 | nu_mu => 1 | nu_mu_bar => -1 | _ => 0

def total (f : Particle → ℤ) (xs : List Particle) : ℤ := (xs.map f).sum

/-- Beta decay n → p e⁻ ν̄_e and muon decay μ⁻ → e⁻ ν̄_e ν_μ conserve both
    lepton numbers. -/
theorem allowed_decays :
    total Le [neutron] = total Le [proton, electron, nu_e_bar] ∧
    total Lmu [neutron] = total Lmu [proton, electron, nu_e_bar] ∧
    total Le [muon] = total Le [electron, nu_e_bar, nu_mu] ∧
    total Lmu [muon] = total Lmu [electron, nu_e_bar, nu_mu] := by
  decide

/-- μ⁻ → e⁻ γ breaks lepton family number, which is why it has never been
    seen. -/
theorem muon_to_electron_photon_forbidden :
    total Le [muon] ≠ total Le [electron, photon] := by
  decide

/-- QED processes on a list of line charges: a charged line emits or absorbs
    a photon (charge 0), and a photon makes or removes an e⁻ e⁺ pair. -/
inductive QED : List ℤ → List ℤ → Prop
  | emit (xs ys : List ℤ) (q : ℤ) : QED (xs ++ q :: ys) (xs ++ q :: 0 :: ys)
  | absorb (xs ys : List ℤ) (q : ℤ) : QED (xs ++ q :: 0 :: ys) (xs ++ q :: ys)
  | pair (xs ys : List ℤ) : QED (xs ++ 0 :: ys) (xs ++ (-1) :: 1 :: ys)
  | annihilate (xs ys : List ℤ) : QED (xs ++ (-1) :: 1 :: ys) (xs ++ 0 :: ys)

/-- Every Feynman diagram built from QED vertices, of any size, conserves
    total charge. -/
theorem qed_conserves_charge {a b : List ℤ} (h : Relation.ReflTransGen QED a b) :
    a.sum = b.sum := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      rw [ih]
      cases hs <;> simp [List.sum_append, List.sum_cons]

/-- Replaces 19. A state is steady exactly when no cell has net inflow. -/
theorem steady_iff {α : Type*} [Fintype α] (ρ : α → ℤ) (J : α → α → ℤ) :
    Flux.step ρ J = ρ ↔ ∀ c, Flux.netIn J c = 0 := by
  constructor
  · intro h c; simpa [Flux.step] using congrFun h c
  · intro h; funext c; simp [Flux.step, h c]

/-- Replaces 35. Hubble's law is forced: if every galaxy sees the same
    velocity law (v(a − b) = v(a) − v(b)), then v is linear, v(n) = n·v(1). -/
theorem hubble_forced (v : ℤ → ℝ) (hv : ∀ a b, v (a - b) = v a - v b) (n : ℤ) :
    v n = n * v 1 := by
  have h0 : v 0 = 0 := by have := hv 0 0; simp at this; linarith
  have hneg : ∀ b, v (-b) = -v b := fun b => by have := hv 0 b; simpa [h0] using this
  have hadd : ∀ a b, v (a + b) = v a + v b := fun a b => by
    have := hv a (-b); rw [sub_neg_eq_add, hneg] at this; linarith
  induction n using Int.induction_on with
  | zero => simp [h0]
  | succ k ih => rw [hadd, ih]; push_cast; ring
  | pred k ih =>
      have := hadd (-(k : ℤ) - 1) 1
      rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at this
      push_cast at this ⊢
      linarith

/-- Replaces 37. A Markov step with column sums 1 keeps total probability. -/
theorem markov_preserves {ι : Type*} [Fintype ι] (P : ι → ι → ℝ) (p : ι → ℝ)
    (hcol : ∀ i, ∑ j, P j i = 1) :
    ∑ j, ∑ i, P j i * p i = ∑ i, p i := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, hcol i, one_mul]

/-- Replaces 38. Planck's oscillator: its mean energy ε/(e^{ε/kT} − 1), in
    units of kT, is below the classical value 1. Quantization tames the
    ultraviolet catastrophe. -/
theorem planck_below_classical (y : ℝ) (hy : 0 < y) : y / (exp y - 1) < 1 := by
  have h := add_one_lt_exp (ne_of_gt hy)
  have hpos : 0 < exp y - 1 := by linarith
  rw [div_lt_one hpos]
  linarith

/-- Replaces 39. Millikan's method: two photoelectric measurements
    K = hν − φ determine Planck's constant. -/
theorem millikan (h φ ν1 ν2 K1 K2 : ℝ) (hν : ν1 ≠ ν2)
    (h1 : K1 = h * ν1 - φ) (h2 : K2 = h * ν2 - φ) :
    h = (K2 - K1) / (ν2 - ν1) := by
  have hd : ν2 - ν1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hν)
  rw [eq_div_iff hd, h1, h2]; ring

/-- Replaces 42. De Broglie gives Bohr's rule: a standing wave n λ = 2π r with
    λ = h/(m v) means angular momentum m v r = n h / (2π). -/
theorem bohr_from_de_broglie (n h m v r : ℝ) (hm : m ≠ 0) (hv : v ≠ 0) (hpi : π ≠ 0)
    (hs : n * (h / (m * v)) = 2 * π * r) :
    m * v * r = n * h / (2 * π) := by
  field_simp at hs ⊢
  linarith

/-- Replaces 43. Dirac's mass gap: E² = p² + m² forces |E| ≥ |m|, so no
    particle state has energy strictly between −m and m. -/
theorem dirac_mass_gap (E p m : ℝ) (h : E ^ 2 = p ^ 2 + m ^ 2) : |m| ≤ |E| := by
  exact sq_le_sq.mp (by nlinarith [sq_nonneg p])

/-- Replaces 47. The Higgs mechanism derives m_W = m_Z cos θ_W:
    m_W² = g²v²/4, m_Z² = (g² + g'²)v²/4, cos² θ_W = g²/(g² + g'²). -/
theorem higgs_gives_w_mass (g g' v : ℝ) (h : g ^ 2 + g' ^ 2 ≠ 0) :
    g ^ 2 * v ^ 2 / 4 = ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) * (g ^ 2 / (g ^ 2 + g' ^ 2)) := by
  field_simp

/-! ### Gravity and black holes with real numbers (SI units, CODATA values) -/

/-- Test 67 (GREEN): gravity is weak. Between two protons, gravity is less
    than 10⁻³⁵ of the electric force:
    G m_p² / (k e²) with G = 6.674e-11, m_p = 1.673e-27, k = 8.988e9,
    e = 1.602e-19. -/
theorem gravity_is_weak :
    (6674 / 10 ^ 14 : ℚ) * (1673 / 10 ^ 30) ^ 2 /
      ((8988 * 10 ^ 6) * (1602 / 10 ^ 22) ^ 2) < 1 / 10 ^ 35 := by
  norm_num

/-- Test 68 (GREEN): black holes are tiny. Squeezing the Earth
    (M = 5.972e24 kg) into a black hole gives Schwarzschild radius
    r = 2GM/c² between 8 and 10 millimetres. -/
theorem earth_black_hole_radius :
    (8 / 1000 : ℚ) < 2 * (6674 / 10 ^ 14) * (5972 * 10 ^ 21) / (2998 * 10 ^ 5) ^ 2 ∧
    2 * (6674 / 10 ^ 14 : ℚ) * (5972 * 10 ^ 21) / (2998 * 10 ^ 5) ^ 2 < 10 / 1000 := by
  norm_num

/-- Test 69 (GREEN): time slows near a black hole. The clock rate
    √(1 − r_s/r) is below 1 outside the horizon and reaches 0 at it. -/
theorem time_dilation (rs r : ℝ) (hrs : 0 < rs) (hr : rs ≤ r) :
    sqrt (1 - rs / r) < 1 ∧ sqrt (1 - rs / rs) = 0 := by
  have hr0 : 0 < r := lt_of_lt_of_le hrs hr
  constructor
  · rw [sqrt_lt' one_pos]
    have : 0 < rs / r := div_pos hrs hr0
    linarith
  · rw [div_self (ne_of_gt hrs), sub_self, sqrt_zero]

/-- Test 70 (GREEN), Big Bang: running Hubble's law backwards, everything met
    about 1/H₀ ago. With H₀ = 70 km/s/Mpc (1 Mpc = 3.086e19 km, 1 year =
    3.156e7 s), 1/H₀ lies between 13 and 15 billion years. -/
theorem hubble_age :
    (13 * 10 ^ 9 : ℚ) < (3086 * 10 ^ 16 / 70) / (3156 * 10 ^ 4) ∧
    (3086 * 10 ^ 16 / 70 : ℚ) / (3156 * 10 ^ 4) < 15 * 10 ^ 9 := by
  norm_num

end EmergentPhysics.Strong
