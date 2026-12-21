module

public import Mathlib.Tactic

@[expose] public section

/-!
# TDD tests 2 and 3: emergent light cone, and ER = EPR without signaling

Substrate: cells on a graph, one tick = one local update.
-/

namespace EmergentPhysics.Emergent

structure Substrate where
  Cell      : Type
  adj       : Cell → Cell → Prop        -- causal (local) links
  dependsOn : Cell → Set Cell           -- what a cell reads each tick

/-- Locality axiom: a cell reads only itself and its causal neighbors. -/
def Local (S : Substrate) : Prop :=
  ∀ c c', c' ∈ S.dependsOn c → c' = c ∨ S.adj c c'

/-- Reachable within n ticks along causal links. -/
inductive Reach (S : Substrate) : ℕ → S.Cell → S.Cell → Prop
  | refl (c) : Reach S 0 c c
  | stay {n a b} : Reach S n a b → Reach S (n+1) a b
  | hop  {n a b c} : S.adj a b → Reach S n b c → Reach S (n+1) a c

/-- Cells whose state can affect `c` after n ticks. -/
def influence (S : Substrate) : ℕ → S.Cell → Set S.Cell
  | 0,   c => {c}
  | n+1, c => ⋃ c' ∈ S.dependsOn c, influence S n c'

/-- Test 2 (GREEN): locality ⇒ a light cone. Max speed = 1 hop per tick. -/
theorem light_cone (S : Substrate) (hL : Local S) :
    ∀ n c c', c' ∈ influence S n c → Reach S n c c' := by
  intro n
  induction n with
  | zero =>
      intro c c' h
      simp only [influence, Set.mem_singleton_iff] at h
      subst h; exact Reach.refl _
  | succ n ih =>
      intro c c' h
      simp only [influence, Set.mem_iUnion] at h
      obtain ⟨m, hm, hc'⟩ := h
      rcases hL c m hm with rfl | hadj
      · exact Reach.stay (ih _ _ hc')
      · exact Reach.hop hadj (ih _ _ hc')

/-- Dynamics on the substrate: each cell's next value is computed by a rule
    that only looks at the cells it depends on. -/
structure Dyn (S : Substrate) (V : Type) where
  rule     : S.Cell → (S.Cell → V) → V
  respects : ∀ c (s s' : S.Cell → V), (∀ c' ∈ S.dependsOn c, s c' = s' c') →
    rule c s = rule c s'

/-- Evolve a state for n ticks. -/
def Dyn.evolve {S : Substrate} {V : Type} (D : Dyn S V) : ℕ → (S.Cell → V) → (S.Cell → V)
  | 0,     s => s
  | n + 1, s => fun c => D.rule c (D.evolve n s)

/-- Test 3b (GREEN): causality. After n ticks, a cell's value depends only on
    the starting values inside its light cone. Changing anything outside
    cannot change it. -/
theorem causality {S : Substrate} {V : Type} (D : Dyn S V) :
    ∀ n c (s s' : S.Cell → V), (∀ c' ∈ influence S n c, s c' = s' c') →
      D.evolve n s c = D.evolve n s' c := by
  intro n
  induction n with
  | zero =>
      intro c s s' h
      exact h c (by simp [influence])
  | succ n ih =>
      intro c s s' h
      apply D.respects
      intro c' hc'
      apply ih
      intro c'' hc''
      exact h c'' (Set.mem_biUnion hc' hc'')

/-! ## ER = EPR

Entangled pairs are joined by an Einstein–Rosen bridge.

Theory v1 (naive): a bridge is just another causal link, so a cell may read
its entangled partner. SUPERSEDED by v2: this signals faster than light. -/

/-- Two cells, no causal links, entangled with each other. -/
def naiveER : Substrate where
  Cell      := Bool
  adj       := fun _ _ => False
  dependsOn := fun c => {c, !c}       -- reads partner through the bridge

/-- With no causal links, reachability never moves. -/
theorem naiveER_reach_stuck : ∀ {n a b}, Reach naiveER n a b → a = b := by
  intro n a b h
  induction h with
  | refl c => rfl
  | stay _ ih => exact ih
  | hop hadj _ _ => exact hadj.elim

theorem naiveER_signals :
    false ∈ influence naiveER 1 true ∧ ¬ Reach naiveER 1 true false := by
  refine ⟨?_, fun h => Bool.noConfusion (naiveER_reach_stuck h)⟩
  show false ∈ ⋃ c' ∈ naiveER.dependsOn true, influence naiveER 0 c'
  exact Set.mem_biUnion (x := false) (by simp [naiveER]) (Set.mem_singleton _)

/-- Theory v2: ER bridges shape geometry, not causation.
    Geometric adjacency = causal links ∪ bridges; `dependsOn` stays local. -/
structure ERSubstrate extends Substrate where
  bridge : Cell → Cell → Prop

/-- Reachable in the emergent geometry (causal links or bridges). -/
inductive GReach (S : ERSubstrate) : ℕ → S.Cell → S.Cell → Prop
  | refl (c) : GReach S 0 c c
  | stay {n a b} : GReach S n a b → GReach S (n+1) a b
  | hop  {n a b c} : (S.adj a b ∨ S.bridge a b) → GReach S n b c →
      GReach S (n+1) a c

/-- Test 3a (GREEN): no signaling. Bridges never enlarge the light cone. -/
theorem er_no_signaling (S : ERSubstrate) (hL : Local S.toSubstrate) :
    ∀ n c c', c' ∈ influence S.toSubstrate n c → Reach S.toSubstrate n c c' :=
  light_cone S.toSubstrate hL

/-- Test 3b (GREEN): bridges only shorten geometric distance. -/
theorem causal_implies_geometric (S : ERSubstrate) :
    ∀ {n a b}, Reach S.toSubstrate n a b → GReach S n a b := by
  intro n a b h
  induction h with
  | refl c => exact GReach.refl c
  | stay _ ih => exact GReach.stay ih
  | hop hadj _ ih => exact GReach.hop (Or.inl hadj) ih

end EmergentPhysics.Emergent
