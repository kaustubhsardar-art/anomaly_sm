module

public import Mathlib

@[expose] public section

/-!
# Rule 8, v6: the number of colors from consistency, without circular inputs

Old test 73 assumed the proton is uud (three quarks), which already means
N = 3. With N colors a baryon has N quarks. This file shows that anomalies,
Higgs masses and neutral atoms allow every odd N, and that two further
consistency conditions single out N = 3 as the smallest choice.

Charges are 6 × hypercharge with N colors and Higgs hypercharge h = 3.
-/

namespace EmergentPhysics.Colors

/-- Anomaly freedom with N colors plus Higgs mass terms. -/
def Consistent (N q u d l e : ℚ) : Prop :=
  2 * q + u + d = 0 ∧                                   -- SU(3)²·U(1)
  N * q + l = 0 ∧                                       -- SU(2)²·U(1)
  2 * N * q + N * u + N * d + 2 * l + e = 0 ∧           -- grav²·U(1)
  2 * N * q ^ 3 + N * u ^ 3 + N * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0 ∧  -- U(1)³
  q + 3 + u = 0 ∧ q - 3 + d = 0 ∧ l - 3 + e = 0          -- Higgs masses

/-- Test 85 (GREEN): for any N the charges are forced: q = 3/N, so
    Q_u = 1/2 + 1/(2N). The cubic anomaly then holds automatically. -/
theorem charges_for_any_N (N q u d l e : ℚ) (hN : N ≠ 0) (h : Consistent N q u d l e) :
    q = 3 / N := by
  obtain ⟨_, h2, hg, _, y1, y2, y3⟩ := h
  have hl : l = -N * q := by linarith
  have hu : u = -q - 3 := by linarith
  have hd : d = 3 - q := by linarith
  have he : e = 3 - l := by linarith
  subst hl hu hd he
  field_simp
  nlinarith

/-- Superseded by 87–89: consistency does not fix N. Five colors also work,
    with every anomaly cancelled. -/
theorem five_colors_consistent :
    Consistent 5 (3 / 5) (-18 / 5) (12 / 5) (-3) 6 := by
  norm_num [Consistent]

/-- Test 86 (GREEN): neutral atoms do not fix N either. With 5 colors a baryon
    of 3 up and 2 down quarks has charge exactly +1, so hydrogen is neutral. -/
theorem five_color_baryon_charge :
    3 * (1 / 2 + (3 / 5 : ℚ) / 6) + 2 * (-1 / 2 + (3 / 5 : ℚ) / 6) = 1 := by
  norm_num

/-- Test 87 (GREEN): Witten's global SU(2) anomaly. Each generation has N
    quark doublets and 1 lepton doublet; their number must be even, so N is odd. -/
theorem witten_forces_odd (N : ℕ) (h : (N + 1) % 2 = 0) : N % 2 = 1 := by
  omega

/-- Test 88 (GREEN): asymptotic freedom with 6 quark flavors needs
    11N − 2·6 > 0, so N ≥ 2. Without it, quarks would not be confined. -/
theorem freedom_needs_two (N : ℕ) (h : 2 * 6 < 11 * N) : 2 ≤ N := by
  omega

/-- Test 89 (GREEN): 3 is the smallest number of colors that is both odd
    (Witten) and asymptotically free. -/
theorem three_is_smallest :
    (3 % 2 = 1 ∧ 2 * 6 < 11 * 3) ∧
      ∀ N : ℕ, (N + 1) % 2 = 0 → 2 * 6 < 11 * N → 3 ≤ N := by
  refine ⟨by norm_num, fun N h1 h2 => ?_⟩
  omega

/-! ### Number of generations -/

/-- CP-violating phases in the quark mixing matrix for N generations
    (Kobayashi–Maskawa). -/
def cpPhases (N : ℕ) : ℕ := (N - 1) * (N - 2) / 2

/-- Test 90 (GREEN): one or two generations have no CP violation. -/
theorem no_cp_below_three : cpPhases 1 = 0 ∧ cpPhases 2 = 0 := by decide

/-- Test 91 (GREEN): three or more generations always have CP violation,
    which a matter–antimatter imbalance (our existence) needs. -/
theorem cp_from_three (N : ℕ) (h : 3 ≤ N) : 1 ≤ cpPhases N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold cpPhases
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have : (3 + k - 1) * (3 + k - 2) = (k + 2) * (k + 1) := by
    rw [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega]
  rw [this]
  nlinarith

/-- Test 92 (GREEN): asymptotic freedom with 3 colors allows at most 8
    generations (2 quark flavors each): 2·(2G) < 11·3. -/
theorem at_most_eight (G : ℕ) (h : 2 * (2 * G) < 11 * 3) : G ≤ 8 := by
  omega

/-- Test 93 (GREEN): 3 is the smallest number of generations with CP
    violation that keeps the strong force asymptotically free. -/
theorem three_generations_smallest :
    (1 ≤ cpPhases 3 ∧ 2 * (2 * 3) < 11 * 3) ∧
      ∀ G, 1 ≤ cpPhases G → 3 ≤ G := by
  refine ⟨⟨by decide, by norm_num⟩, fun G hG => ?_⟩
  by_contra hlt
  interval_cases G <;> simp_all [cpPhases]

end EmergentPhysics.Colors
