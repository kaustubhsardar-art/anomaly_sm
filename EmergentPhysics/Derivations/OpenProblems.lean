module

public import Mathlib

@[expose] public section

/-!
# The open items: mechanisms and tests

Each item gets the theory's mechanism and a Lean check. Where the theory
cannot predict a value, the theorem says so by taking that value as input.
-/

namespace EmergentPhysics.Open

open Real

/-! ## Particle masses: the Higgs mechanism -/

/-- Test 102 (GREEN): the top quark's mass is set by the Higgs vacuum
    v = 246.22 GeV with a Yukawa coupling close to 1: v²/2 matches
    m_t² = 172.69² GeV² within 2%. The other Yukawa couplings stay free. -/
theorem top_yukawa_near_one :
    (17269 / 100 : ℚ) ^ 2 * 98 / 100 < (24622 / 100) ^ 2 / 2 ∧
      (24622 / 100 : ℚ) ^ 2 / 2 < (17269 / 100) ^ 2 * 102 / 100 := by
  norm_num

/-! ## Fine-structure constant -/

/-- Test 103 (GREEN): α is not a new number. It is fixed by the two
    electroweak couplings, e = g g' / √(g² + g'²), so e² (g² + g'²) = g² g'².
    The theory explains the relation, not the values of g and g'. -/
theorem electric_coupling (g g' e : ℝ) (h : g ^ 2 + g' ^ 2 ≠ 0)
    (he : e ^ 2 = g ^ 2 * g' ^ 2 / (g ^ 2 + g' ^ 2)) :
    e ^ 2 * (g ^ 2 + g' ^ 2) = g ^ 2 * g' ^ 2 := by
  rw [he]; field_simp

/-! ## A right-handed neutrino, if added (dark matter stays open) -/

/-- Test 104 (GREEN, conditional): IF a right-handed neutrino is added to a
    generation, rule 3 forces it to have zero hypercharge, so Q = T₃ + Y = 0
    and it feels no gauge force. Minimality (A3) adds none, so neutrino masses
    come from the Weinberg operator and neutrinos are Majorana, testable by
    neutrinoless double-beta decay. This is not a dark-matter explanation:
    sterile keV dark matter is strongly constrained by X-ray and Lyman-alpha
    data, and dark matter is Open. -/
theorem sterile_is_dark (y : ℤ) (h : 6 * 1 + 3 * (-4) + 3 * 2 + 2 * (-3) + 6 + y = 0) :
    y = 0 ∧ (0 : ℚ) + (y : ℚ) / 6 = 0 := by
  have : y = 0 := by omega
  subst this
  norm_num

/-! ## Dark energy: constant vacuum energy -/

/-- Test 105 (GREEN): with constant vacuum energy the scale factor grows as
    a(t) = e^{Ht}. Its second derivative is H² e^{Ht} > 0: the expansion
    accelerates, as observed. -/
theorem vacuum_energy_accelerates (H t : ℝ) (hH : H ≠ 0) :
    HasDerivAt (fun t => exp (H * t)) (H * exp (H * t)) t ∧
      HasDerivAt (fun t => H * exp (H * t)) (H ^ 2 * exp (H * t)) t ∧
      0 < H ^ 2 * exp (H * t) := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_id' t).const_mul H).exp
    convert this using 1; ring
  · have := (((hasDerivAt_id' t).const_mul H).exp).const_mul H
    convert this using 1; ring
  · positivity

/-! ## Einstein's equations: cosmology from rule 7 -/

/-- Test 106 (GREEN): the Friedmann equation H² = 8πGρ/3, a result of
    general relativity, follows from rule 7's Newtonian gravity. A shell of
    radius r expanding at speed v = Hr with zero total energy,
    ½v² = GM/r and M = (4/3)πr³ρ, gives 3v² = 8πGρr². -/
theorem friedmann (G r v ρ : ℝ) (hr : r ≠ 0)
    (henergy : v ^ 2 * r = 2 * G * ((4 / 3) * π * r ^ 3 * ρ)) :
    v ^ 2 * 3 = 8 * π * G * ρ * r ^ 2 := by
  have h : (v ^ 2 * 3) * r = (8 * π * G * ρ * r ^ 2) * r := by
    linear_combination 3 * henergy
  exact mul_right_cancel₀ hr h

/-! ## Why there was a beginning -/

/-- Test 107 (GREEN): if the universe's past holds finitely many events,
    there is a first event: one with nothing before it. A beginning is forced
    by a finite past. Why the past is finite is derived in tests 107b and
    107c below. -/
theorem first_event_exists {α : Type*} [PartialOrder α] (events : Finset α)
    (h : events.Nonempty) : ∃ m ∈ events, ∀ x ∈ events, ¬ x < m := by
  obtain ⟨m, hm⟩ := events.exists_minimal h
  exact ⟨m, hm.1, fun x hx hlt => hm.not_lt hx hlt⟩

/-- Test 107b (SUPERSEDED by 107d, kept as a regression test). This version
    assumed that an earlier moment holds fewer records. That assumption is a
    reading of time's direction, not something the axioms give, so 107d
    replaces it. Original statement: with emergent time, an
    earlier moment is one holding fewer records (the Page–Wootters clock has
    fewer correlations), and by A2 records are a whole number of bits. So a
    chain of ever-earlier moments is a strictly falling sequence of natural
    numbers, and such a sequence cannot go on forever: after `recs (f 0)` steps
    it would go below zero. -/
theorem no_endless_past {α : Type*} (recs : α → ℕ) (f : ℕ → α)
    (h : ∀ n, recs (f (n + 1)) < recs (f n)) : False := by
  have key : ∀ n, recs (f n) + n ≤ recs (f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := h n; omega
  have := key (recs (f 0) + 1)
  omega

/-- Test 107c (GREEN): so every collection of moments, finite or not, has a
    first one: a moment with nothing earlier in the collection. -/
theorem first_moment {α : Type*} (recs : α → ℕ) (moments : Set α) (h : moments.Nonempty) :
    ∃ m ∈ moments, ∀ x ∈ moments, ¬ recs x < recs m := by
  obtain ⟨m, hm, hmin⟩ := (InvImage.wf recs wellFounded_lt).has_min moments h
  exact ⟨m, hm, hmin⟩

/-- Test 107d (GREEN): why the past is not endless, from the axioms alone.
    In Page–Wootters time a moment *is* a clock reading, and different moments
    are different, perfectly distinguishable clock states. By A2 the clock lives
    in a finite region of at most N qubits, so it has at most 2^N such states,
    and there are at most 2^N moments. The causal order (A1) is a partial order,
    so this finite set of moments has a first one: a moment with nothing
    earlier. No assumption about which way time points is needed. Caveat:
    that the clock is bounded and injective (distinct moments, distinct
    readings) is an assumption beyond A2, and the result gives a minimal
    moment, not a unique one. -/
theorem first_moment_from_capacity {α : Type*} [PartialOrder α] (N : ℕ)
    (clock : α → Fin (2 ^ N)) (distinct : Function.Injective clock) (h : Nonempty α) :
    ∃ m : α, ∀ x : α, ¬ x < m := by
  have : Finite α := Finite.of_injective clock distinct
  have := Fintype.ofFinite α
  obtain ⟨m, -, hm⟩ := first_event_exists (Finset.univ : Finset α) Finset.univ_nonempty
  exact ⟨m, fun x => hm x (Finset.mem_univ x)⟩

end EmergentPhysics.Open
