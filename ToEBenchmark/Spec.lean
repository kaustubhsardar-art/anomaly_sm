module

public import Mathlib

@[expose] public section

/-!
# A test suite for any theory of everything

A theory plugs in as a `Candidate`: the numbers and laws it outputs. It
passes the suite by proving `Passes`. This file depends only on Mathlib, not
on any particular theory.

The suite checks agreement with established physics and internal
consistency. It cannot check that outputs are *derived* rather than typed in;
judge that by reading how a candidate builds its instance.
-/

namespace ToEBenchmark

open Real

/-- Hypercharge anomaly freedom with N colors, in units of 6Y for
    Q_L, u^c, d^c, L, e^c. -/
def AnomalyFree (N q u d l e : ℚ) : Prop :=
  2 * q + u + d = 0 ∧ N * q + l = 0 ∧
  2 * N * q + N * u + N * d + 2 * l + e = 0 ∧
  2 * N * q ^ 3 + N * u ^ 3 + N * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0

/-- What a theory of everything must output. -/
structure Candidate where
  /-- Number of quark colors. -/
  colors : ℕ
  /-- Number of generations of matter. -/
  generations : ℕ
  /-- Hypercharges ×6 of Q_L, u^c, d^c, L, e^c. -/
  yQ : ℚ
  yu : ℚ
  yd : ℚ
  yL : ℚ
  ye : ℚ
  /-- Newton's constant and the force between masses M, m at distance r. -/
  G : ℝ
  force : ℝ → ℝ → ℝ → ℝ
  /-- Energy and momentum of a particle of mass m at speed v (c = 1). -/
  energy : ℝ → ℝ → ℝ
  momentum : ℝ → ℝ → ℝ
  /-- Spin correlation of an entangled pair measured at angles a, b. -/
  corr : ℝ → ℝ → ℝ

/-- Electric charges Q = T₃ + Y. -/
def Candidate.qUp (T : Candidate) : ℚ := 1 / 2 + T.yQ / 6
def Candidate.qDown (T : Candidate) : ℚ := -1 / 2 + T.yQ / 6
def Candidate.qNeutrino (T : Candidate) : ℚ := 1 / 2 + T.yL / 6
def Candidate.qElectron (T : Candidate) : ℚ := -1 / 2 + T.yL / 6

/-- The CHSH combination of four correlations. -/
def chsh (E : ℝ → ℝ → ℝ) (a a' b b' : ℝ) : ℝ := E a b + E a b' + E a' b - E a' b'

/-- The tests. -/
structure Passes (T : Candidate) : Prop where
  /-- T1: the quantum theory is consistent (no gauge anomalies). -/
  anomaly_free : AnomalyFree T.colors T.yQ T.yu T.yd T.yL T.ye
  /-- T2: the observed electric charges. -/
  charges : T.qUp = 2 / 3 ∧ T.qDown = -1 / 3 ∧ T.qElectron = -1 ∧ T.qNeutrino = 0
  /-- T3: atoms are neutral (proton uud vs electron). -/
  neutral_atoms : 2 * T.qUp + T.qDown + T.qElectron = 0
  /-- T4: three colors. -/
  three_colors : T.colors = 3
  /-- T5: three generations. -/
  three_generations : T.generations = 3
  /-- T6: Newton's law of gravity. -/
  newton : ∀ M m r, r ≠ 0 → T.force M m r = T.G * M * m / r ^ 2
  /-- T7: gravity attracts. -/
  attractive : 0 < T.G
  /-- T8: special relativity's mass shell E² − p² = m² below light speed. -/
  mass_shell : ∀ m v, |v| < 1 → T.energy m v ^ 2 - T.momentum m v ^ 2 = m ^ 2
  /-- T9: correlations are valid (between −1 and 1). -/
  corr_bounded : ∀ a b, |T.corr a b| ≤ 1
  /-- T10: entanglement beats every local hidden-variable theory (Bell). -/
  bell_violation : ∃ a a' b b', 2 < |chsh T.corr a a' b b'|

/-! ## The suite rejects known-wrong theories -/

/-- A theory where only quarks carry hypercharge (yL = 0) fails T2: the
    electron would have charge −1/2. -/
theorem quarks_only_fails (T : Candidate) (h : T.yL = 0) : ¬ Passes T := by
  intro hp
  have := hp.charges.2.2.1
  simp [Candidate.qElectron, h] at this
  norm_num at this

/-- Any local hidden-variable theory (outcomes fixed ±1 in advance, so
    correlations are products A(a)·B(b)) fails T10. -/
theorem local_realism_fails (T : Candidate) (A B : ℝ → ℝ)
    (hA : ∀ x, A x = 1 ∨ A x = -1) (hB : ∀ x, B x = 1 ∨ B x = -1)
    (hcorr : T.corr = fun a b => A a * B b) : ¬ Passes T := by
  intro hp
  obtain ⟨a, a', b, b', h⟩ := hp.bell_violation
  rw [hcorr] at h
  unfold chsh at h
  rcases hA a with h1 | h1 <;> rcases hA a' with h2 | h2 <;>
    rcases hB b with h3 | h3 <;> rcases hB b' with h4 | h4 <;>
    simp only [h1, h2, h3, h4] at h <;> norm_num at h

/-- A theory with four colors fails T4, whatever else it gets right. -/
theorem four_colors_fails (T : Candidate) (h : T.colors = 4) : ¬ Passes T := by
  intro hp
  have := hp.three_colors
  omega

end ToEBenchmark
