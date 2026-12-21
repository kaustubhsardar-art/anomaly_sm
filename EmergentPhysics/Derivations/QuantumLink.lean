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
flux stays inside one qubit (125b) and charge is conserved (125c). Tests 126 and 126b extend this
from a ring to any finite graph, so it runs on the random cell graph itself.
Tests 127 and 127b give the non-abelian gauge
invariance for SU(2) and SU(3) links. Tests 128 and 128b make non-abelian links
finite (rishons). Open: the continuum limit.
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

/-! ## On any cell graph -/

section AnyGraph

variable {V Ed : Type*} [Fintype Ed] [DecidableEq V] [DecidableEq Ed]

/-- A directed cell graph: each edge (link) has a source and a target cell. -/
structure CellGraph (V Ed : Type*) where
  src : Ed → V
  dst : Ed → V

/-- Flux on every link, charge on every cell. -/
structure GState (V Ed : Type*) where
  E : Ed → ℤ
  Q : V → ℤ

/-- Gauss's law at cell v: flux out minus flux in minus charge. -/
def divergence (G : CellGraph V Ed) (s : GState V Ed) (v : V) : ℤ :=
  (∑ e, if G.src e = v then s.E e else 0) - (∑ e, if G.dst e = v then s.E e else 0) - s.Q v

/-- Hop along link e₀: its flux goes up by one, a unit of charge moves from
    its target cell to its source cell. -/
def ghop (G : CellGraph V Ed) (s : GState V Ed) (e₀ : Ed) : GState V Ed where
  E := fun e => s.E e + if e = e₀ then 1 else 0
  Q := fun v => s.Q v + (if G.src e₀ = v then 1 else 0) - (if G.dst e₀ = v then 1 else 0)

omit [DecidableEq V] in
/-- Raising one link's flux changes a sum over links by that link's term. -/
theorem sum_bump (s : GState V Ed) (e₀ : Ed) (P : Ed → Prop) [DecidablePred P] :
    (∑ e, if P e then s.E e + (if e = e₀ then 1 else 0) else 0)
      = (∑ e, if P e then s.E e else 0) + (if P e₀ then 1 else 0) := by
  rw [show (if P e₀ then (1:ℤ) else 0) = ∑ e, if e = e₀ then (if P e then 1 else 0) else 0 by simp]
  rw [← Finset.sum_add_distrib]; congr 1; funext e
  by_cases he : e = e₀
  · subst he; by_cases h : P e <;> simp [h]
  · simp [he]

/-- Test 126 (GREEN): on any finite cell graph, including the random graph of
    rule 1, hopping preserves Gauss's law at every cell. Extends 125 from a ring
    to the graph the rules actually give. -/
theorem gauss_any_graph (G : CellGraph V Ed) (s : GState V Ed) (e₀ : Ed) (v : V) :
    divergence G (ghop G s e₀) v = divergence G s v := by
  simp only [divergence, ghop]
  rw [sum_bump s e₀ (fun e => G.src e = v), sum_bump s e₀ (fun e => G.dst e = v)]
  by_cases a : G.src e₀ = v <;> by_cases b : G.dst e₀ = v <;> simp [a, b] <;> ring

omit [Fintype Ed] in
/-- Test 126b (GREEN): total charge is conserved on any graph. -/
theorem charge_any_graph [Fintype V] (G : CellGraph V Ed) (s : GState V Ed) (e₀ : Ed) :
    ∑ v, (ghop G s e₀).Q v = ∑ v, s.Q v := by
  simp only [ghop]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

end AnyGraph

/-! ## Non-abelian links: SU(2) and SU(3) -/

section NonAbelian

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Test 127 (GREEN): non-abelian gauge invariance on a cell link, for any
    unitary group, so for SU(2) and SU(3). Matter ψ on two cells, a link matrix
    U between them. Under gauge changes gₛ, g_d at the two cells (ψ ↦ gψ,
    U ↦ gₛ U g_d†) the hopping term ψₛ† U ψ_d is unchanged. -/
theorem hop_gauge_invariant (ψs ψd : N → ℂ) (U gs gd : Matrix N N ℂ)
    (hs : gs ∈ unitaryGroup N ℂ) (hd : gd ∈ unitaryGroup N ℂ) :
    star (gs *ᵥ ψs) ⬝ᵥ ((gs * U * star gd) *ᵥ (gd *ᵥ ψd)) = star ψs ⬝ᵥ (U *ᵥ ψd) := by
  rw [mem_unitaryGroup_iff'] at hs hd
  rw [mulVec_mulVec, Matrix.mul_assoc (gs * U), hd, Matrix.mul_one, star_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← star_eq_conjTranspose, hs,
    Matrix.one_mul]

/-- Test 127b (GREEN): the Wilson loop around a triangle of cells,
    tr(U₁U₂U₃), is gauge invariant. This is the gauge field's own energy term. -/
theorem plaquette_invariant (U₁ U₂ U₃ g₁ g₂ g₃ : Matrix N N ℂ)
    (h₂ : g₂ ∈ unitaryGroup N ℂ) (h₃ : g₃ ∈ unitaryGroup N ℂ) (h₁ : g₁ ∈ unitaryGroup N ℂ) :
    trace ((g₁ * U₁ * star g₂) * (g₂ * U₂ * star g₃) * (g₃ * U₃ * star g₁))
      = trace (U₁ * U₂ * U₃) := by
  rw [mem_unitaryGroup_iff'] at h₁ h₂ h₃
  have e : (g₁ * U₁ * star g₂) * (g₂ * U₂ * star g₃) * (g₃ * U₃ * star g₁)
      = g₁ * (U₁ * U₂ * U₃) * star g₁ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star g₂) g₂, h₂, Matrix.one_mul,
      ← Matrix.mul_assoc (star g₃) g₃, h₃, Matrix.one_mul]
  rw [e, trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [show star g₁ * g₁ = 1 from h₁, Matrix.one_mul]

end NonAbelian

/-! ## Finite non-abelian links: rishons -/

namespace Rishon

/-- A rishon link for SU(N): which colours are occupied at the left and right
    ends. Finite: 2N fermionic modes in all. -/
structure Link (N : ℕ) where
  L : Finset (Fin N)
  R : Finset (Fin N)

/-- U^{ab}: move a rishon of colour b from the right end to colour a on the left end. -/
def apply {N : ℕ} (l : Link N) (a b : Fin N) (_hb : b ∈ l.R) (_ha : a ∉ l.L) : Link N :=
  ⟨insert a l.L, l.R.erase b⟩

/-- Test 128 (GREEN): the link operator U^{ab} = c_a c_b† conserves the number of
    rishons on the link. Fixing that number makes each non-abelian link a finite
    quantum system, as rule 2 requires (Brower, Chandrasekharan and Wiese). -/
theorem rishon_number_conserved {N : ℕ} (l : Link N) (a b : Fin N) (hb : b ∈ l.R) (ha : a ∉ l.L) :
    (apply l a b hb ha).L.card + (apply l a b hb ha).R.card = l.L.card + l.R.card := by
  simp only [apply]
  rw [Finset.card_insert_of_notMem ha, Finset.card_erase_of_mem hb]
  have := Finset.card_pos.mpr ⟨b, hb⟩
  omega

/-- Test 128b (GREEN): with N rishons on 2N modes, an SU(3) link has 20 states
    and an SU(2) link 6, about 4.3 and 2.6 qubits. -/
theorem link_space_su3 : Nat.choose 6 3 = 20 := by decide
theorem link_space_su2 : Nat.choose 4 2 = 6 := by decide

end Rishon

end EmergentPhysics.QuantumLink
