module

public import Mathlib

@[expose] public section

/-!
# A gauge field built on the cells: the U(1) quantum link model

A first step on the review's main weakness, that nothing built the Standard
Model as dynamics on the cells. Here electromagnetism-like gauge dynamics is
built directly: one qubit of electric flux per link (rule 2), charges on the
sites, and the hopping move ψ†ₓ Uₓ ψₓ₊₁ acting on basis states (Chandrasekharan
and Wiese 1997). Lean proves Gauss's law is preserved everywhere (125), the
flux stays inside one qubit (125b) and charge is conserved (125c). Open: the
continuum limit, SU(2) and SU(3) links (rishons), and two or three dimensions.
-/

namespace EmergentPhysics.QuantumLink

variable {n : ℕ}

/-- A basis state of the model on a ring of n sites: integer flux E on the link
    from y to y + 1, integer charge Q at site y. -/
structure LinkState (n : ℕ) where
  E : ZMod n → ℤ
  Q : ZMod n → ℤ

/-- Gauss's law at site y: flux out minus flux in minus charge. -/
def gauss (s : LinkState n) (y : ZMod n) : ℤ := s.E y - s.E (y - 1) - s.Q y

/-- Hop across link x: flux on x goes up by one, a unit of charge moves from x+1 to x. -/
def hop (s : LinkState n) (x : ZMod n) : LinkState n where
  E := Function.update s.E x (s.E x + 1)
  Q := Function.update (Function.update s.Q x (s.Q x + 1)) (x + 1) (s.Q (x + 1) - 1)

/-- Test 125 (GREEN): the hopping move leaves Gauss's law unchanged at every
    site. So gauge invariance is a property of the cell dynamics, not added. -/
theorem gauss_preserved (h1 : (1 : ZMod n) ≠ 0) (s : LinkState n) (x y : ZMod n) :
    gauss (hop s x) y = gauss s y := by
  have hx1 : x + 1 ≠ x := by intro h; apply h1; linear_combination h
  simp only [gauss, hop]
  by_cases hy : y = x
  · subst hy
    have : y - 1 ≠ y := by intro h; apply h1; linear_combination -h
    simp [this, Ne.symm hx1]; ring
  · by_cases hy1 : y = x + 1
    · subst hy1
      have : x + 1 - 1 = x := by ring
      simp [this, hx1]; ring
    · have h2 : y - 1 ≠ x := by intro h; apply hy1; linear_combination h
      simp [hy, hy1, h2]

/-- Test 125b (GREEN): if every link holds flux 0 or 1 (one qubit, rule 2) and
    the move acts on a link at 0, every link still holds 0 or 1. Rule 2 is the
    quantum link truncation: the raising operator kills flux 1. -/
theorem flux_stays_one_qubit (s : LinkState n) (x : ZMod n) (hE : s.E x = 0)
    (hall : ∀ z, s.E z = 0 ∨ s.E z = 1) : ∀ z, (hop s x).E z = 0 ∨ (hop s x).E z = 1 := by
  intro z
  simp only [hop, Function.update_apply]
  split_ifs with h
  · subst h; right; rw [hE]; rfl
  · exact hall z

/-- Test 125c (GREEN): total charge is conserved by the move. -/
theorem charge_conserved [Fintype (ZMod n)] (h1 : (1 : ZMod n) ≠ 0) (s : LinkState n) (x : ZMod n) :
    ∑ y, (hop s x).Q y = ∑ y, s.Q y := by
  have hx1 : x + 1 ≠ x := by intro h; apply h1; linear_combination h
  have e : (hop s x).Q = fun y => s.Q y + (if y = x then 1 else 0) - (if y = x + 1 then 1 else 0) := by
    funext y; simp only [hop, Function.update_apply]
    by_cases hy : y = x + 1
    · subst hy; simp [hx1]
    · by_cases hy2 : y = x
      · subst hy2; simp [Ne.symm hx1]
      · simp [hy, hy2]
  rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

end EmergentPhysics.QuantumLink
