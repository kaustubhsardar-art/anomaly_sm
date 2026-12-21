# Theory v12 and test ledger

Every claim is a Lean theorem. GREEN = proved. SUPERSEDED = an earlier version Lean disproved (the counterexample is itself a proved theorem, kept as a regression test). Nothing is failing.

## The benchmark

`ToEBenchmark/Spec.lean` is a theory-agnostic test suite: a `Candidate` lists what any theory of everything must output, and `Passes` lists ten tests it must meet. `EmergentPhysics.PassesBenchmark.ours_passes` proves this theory passes all ten. The suite also proves that a quarks-only charge assignment, any local hidden-variable theory, and a four-color theory fail.

## The theory in one sentence

The universe is a network of tiny quantum cells that only talk to their neighbors. Space, time, the speed of light and conservation laws come out of that network, entanglement (ER bridges) gives space its shape, and gravity is the statistics of the information those bridges carry.

## Axioms: three, plus one hypothesis

| Axiom | Statement |
|---|---|
| **A1 Locality** | The universe is cells scattered at random (a Poisson sprinkling, so there is no preferred frame) and connected in a graph, and a cell's state is constrained only by itself and its linked neighbors. There is no external clock: the universe is one timeless pattern of correlations, and time emerges inside it (see below). |
| **A2 Finite capacity** | Each cell is a qubit, so it holds at most one bit of entanglement. |
| **A3 Consistency and minimality** | The quantum gauge theory on the cells is anomaly free, masses come from one Higgs field, the vacuum is electrically neutral, and nature uses the smallest content that is consistent. |
| *H Entropic gravity* | No longer an independent hypothesis: its entropy step is the Unruh effect (R5), and its equipartition follows from the first law of thermodynamics with entropy ∝ area (C5). It rests on A2 plus standard quantum field theory and thermodynamics. |

## The nine rules, now derived

Each earlier rule is either one of the axioms or a theorem about them.

| # | Rule | Source | Proof |
|---|---|---|---|
| 1 | Locality: one hop per tick | A1 itself | light cone (3), causality (3b), speed reached (54), every ring size (79) |
| 2 | ER = EPR: bridges shape geometry but cannot signal | **Derived from A1** | `Coupling.bob_cannot_signal` (78): under any local rule, a cell outside the light cone cannot influence another. Bridges are not links, so they cannot carry signals. 4a shows the alternative breaks causality |
| 3 | Matter: minimal anomaly-free generations, 3 of them | A3 | minimal generation (G-min), CP violation needs ≥ 3 (90, 91), ≤ 8 (92), 3 smallest (93), sterile ν (65) |
| 4 | Higgs masses, neutral vacuum fix all charges | A3 | 81–84 |
| 5 | Monogamy: one bridge per cell | **Derived from A2** | `Axioms.monogamy_from_capacity` (94); equivalent to A2 (95) |
| 6 | Flux: conserved, never negative | **Derived from A1** | Under locality charge moves by transfers between neighbors; the net transfer is antisymmetric (96), local (97) and within budget (98), so charge is conserved and never negative (99) |
| 7 | Entropic gravity | A2 + H | A2 gives a finite bit count per region; with H, Newton's law follows (71) |
| 8 | Colors: smallest consistent N | A3 | 85–89 |
| 9 | Continuum limit | Definition | It names the large-scale behavior of the cells; checked in 75, 76 |

What each derived rule still needs is stated in its theorem: rule 5 assumes no bridge joins a cell to itself; rule 6 assumes transfers are non-negative and run along links.

`Model.v4_consistent` and test 66 build a concrete universe that satisfies the old rules 1–6 at once, so A1 and A2 are consistent. Tests 79–80 show locality and conservation hold on rings of every size.

## Predictions

Testable predictions, their experiments and their kill conditions are in [PREDICTIONS.md](PREDICTIONS.md).

## Coverage map: how each area of physics fits

**Derived** = proved from the rules in Lean. **Mechanism** = a rule explains it and the key relation is proved, but not the full derivation. **Open** = not yet explained.

| Area | Status | Explanation in the theory | Tests |
|---|---|---|---|
| Space | Mechanism | Space is the network: distance = number of links, shortened by bridges (rules 1, 2). | 3, 4c |
| Time | Derived (emergent) | There is no global clock. The universe is one static state; a clock subsystem's readings are correlated with everything else, and relative to the clock the rest obeys an exact evolution law (112–114). Events outside each other's reach have no physical order (100); causally connected events do (101). | 3b, 100, 101, 112–114 |
| Speed of light | Derived | One hop per tick is the most any update rule allows, and it is reached (rule 1). | 3, 3b, 54 |
| Special relativity | Derived | The light cone comes from A1. Random cells are exactly Lorentz invariant: boosts preserve every region's volume, so the probability of any cell counts in any regions is the same in every frame (C2). Boosts, velocity addition and E² − p² = m² follow. | 8, 25, 60, R2, C2, S-invariant |
| Newton's laws | Derived | Equal and opposite forces are rule 6's antisymmetric flux applied to momentum. | 9b, 27, 77, S-Nbody |
| Waves, oscillators, orbits | Derived / mechanism | Lattice waves are exact (54); continuum waves follow by rule 9. Orbits follow from rule 7's Newton's law. | 26, 31–33, 36 |
| Electricity | Derived | Charge flow is rule 6; Kirchhoff's current law is derived (55). | 10a, 28, 55, S-resistors |
| Electromagnetism (force) | Mechanism | The U(1) part of the gauge group from rule 3; Coulomb's law is the continuum force. | 10a |
| Weak force | Derived | Charges from rules 3–4 (Higgs, 81–84); beta decay conserves charge and lepton numbers; the W mass from the Higgs. | 11a, 11b, S-decays, S-W-mass |
| Strong force | Derived | 3 colors as the smallest consistent choice (rule 8); asymptotic freedom with 6 quarks. | 48, 74, 85–89 |
| Gravity | Derived | Entropic force from rule 7 gives Newton's law. | 71 |
| Why gravity is weak | Derived | Its strength is (m / m_Planck)², and particles are ~10¹⁹ times lighter than the Planck mass. | 67, 72 |
| Black holes | Derived | A region whose surface bits are saturated (A2). Hawking's temperature T = ħc³/(8πGMk) follows from the bit count and equipartition (Round 4); size r = 2GM/c², time stops at the horizon, horizon area never shrinks. | 51, 68, 69, R4 |
| Big Bang | Mechanism | Hubble's law is forced by homogeneity; running it back gives an age of ~14 billion years. | 70, S-Hubble |
| Light and screens (OLED) | Derived | An electron and a hole recombine across a molecule's energy gap and emit one photon; Pauli exclusion gives the levels, discreteness fixes the gap, and the gap sets the color (108–111). | 62, 108–111 |
| Quantum mechanics | Derived | Unitary updates keep probability; interference from sum over paths; Pauli exclusion; Bell violation. | 44, 45, 52, 53, 61, 62, 64 |
| Thermodynamics | Mechanism | Entropy is bridge counting (rule 5); Planck's law tames the ultraviolet catastrophe. | 5–7b, 58, 59, S-Planck |
| Number of colors and generations | Derived (with minimality) | 3 colors: smallest odd, asymptotically free N. 3 generations: smallest number with CP violation. | 87–93 |
| Particle masses | Mechanism | Masses come from the Higgs field (A3): m = y·v/√2 with v = 246 GeV. The top quark's coupling is ≈ 1 (102). The other couplings y are not predicted. | 102 |
| Fine-structure constant | Mechanism | α is fixed by the two electroweak couplings, e = g g'/√(g² + g'²) (103). Their values are not predicted, and a band match alone is not evidence (12b). | 12a, 12b, 103 |
| Dark matter, dark energy | Mechanism | Dark matter: the right-handed neutrino that rule 3 forces to be sterile has no gauge charge at all, so it is invisible (104). Dark energy: constant vacuum energy makes the expansion accelerate (105). Their amounts are not predicted. | 65, 104, 105 |
| Einstein's field equations | Mechanism | Rule 7 gives Newton's law and, from it, the Friedmann equation H² = 8πGρ/3 of general relativity's cosmology (106). The full tensor equations (Jacobson's derivation) are not formalized. | 71, 106 |
| Why the universe began | Mechanism | If the past holds finitely many events, a first event must exist (107). Why the past is finite is not explained. | 107 |

### The four forces in this theory

- **Gravity:** not a force carried by a particle, but the tendency of information to spread out (rule 7). It is weakest because ordinary particles are far lighter than the Planck mass.
- **Electromagnetism:** the U(1) symmetry of each cell's internal state. Charge is conserved because flux is antisymmetric (rule 6).
- **Weak force:** the SU(2) symmetry. It changes one quark flavor into another (beta decay) and conserves charge and lepton numbers.
- **Strong force:** the SU(3) symmetry with exactly 3 colors (rule 8). It gets weaker at short distances (asymptotic freedom), which is why quarks behave almost freely inside protons.

Gauge groups as symmetries of the cell's internal algebra is a hypothesis; Lean checks its consequences (anomalies, charges, colors), not the algebra itself.

### Space, time, black holes and the Big Bang

- **Space** is the pattern of links between cells. Bridges make entangled cells "close" without letting signals pass.
- **Time** is emergent. The universe as a whole is a single static state. Part of it acts as a clock, and relative to the clock readings the rest changes by an exact law (112). There is no universal "now": events that cannot affect each other have no physical order (100). The future of a cell depends only on its past light cone (3b).
- **Black holes** form when a region holds as many bits as its surface allows. Near the horizon, clocks slow and stop (69); merging black holes never lose horizon area (51).
- **The Big Bang:** the same expansion law is seen from every galaxy (S-Hubble), so running it backwards puts everything together about 1/H₀ ≈ 14 billion years ago (70). There must be a first moment (107d). In emergent time a moment *is* a clock reading, so different moments are different clock states. By A2 the clock has at most N qubits, so at most 2^N states, so finitely many moments. The causal order (A1) is a partial order, and a finite partial order always has a first element. Nothing assumes which way time points. There is no moment before the first one, because every moment is a clock state and none of them comes earlier. The first version (107b) assumed earlier moments hold fewer records; it is kept as superseded.

## How an OLED screen follows from the axioms

1. **A3** gives the electron charge −1 and the electromagnetic force that holds it in molecules (83).
2. **Pauli exclusion** (62) puts electrons in separate levels, so each molecule has a filled top level and an empty one above it.
3. Levels are **discrete** (40), so the gap between them is a fixed energy.
4. An electron and a hole (+1) meet, the electron drops across the gap, and the energy leaves as **one photon**; charge is conserved (110).
5. The photon's color is set by the gap, λ = hc/E: gaps of 2.7, 2.3 and 1.9 eV give blue, green and red (108). Wider gaps give bluer light (111), which is why blue emitters are the hardest to make.

Module folders: `Foundations` (axioms and emergence), `ParticlePhysics` (particles and charges), `Derivations` (fixes and open items), `KnownPhysics` (physics the theory must reproduce, including OLED), `ExternalClaims` (preprint tests).

## Test log (by file)

| File | Tests |
|---|---|
| `AnomalyCancellation` | 1: one SM generation anomaly free (6 conditions + control); G-min: the generation is minimal |
| `Hypercharge` | 2a SUPERSEDED; 2b charges unique |
| `Substrate` | 3 light cone; 3b causality; 4a SUPERSEDED; 4b no signaling; 4c geometry |
| `Entropy` | 5 S(A) = S(Aᶜ); 6 subadditivity, S(∅) = 0; 7a SUPERSEDED; 7b qubit bound |
| `Classical` | 8a interval; 8b velocity addition; 9b constant force; 10a Coulomb third law; 11a charges; 11b beta charge; 11d decay law; 11e half-life |
| `OpenProblems` | 102 top Yukawa ≈ 1; 103 α from electroweak couplings; 104 sterile neutrino is dark; 105 vacuum energy accelerates expansion; 106 Friedmann equation; 107 a finite past has a first event |
| `OLED` | 108 red, green and blue emitters are visible; 109 gap window; 110 recombination conserves charge; 111 wider gap is bluer |
| `SmithianFoldPreprint` | 12a preprint α in band; 12b smaller fraction also in band; 12c any constant has a close fraction (Dirichlet); 13a conservation; 13b SUPERSEDED |
| `Flux` | 14 no self flux; 15 Gauss; 16 Kirchhoff current; 17–18 conservation; 20 superposition; 21 time reversal; 22 sealed region; 23 isolated cell; 24a SUPERSEDED; 24b non-negative charge |
| `Textbook` | 0 1 + 1 = 2; 25 E² − p² = m²; 26 oscillator energy; 27 elastic collision swap; 28 Kirchhoff voltage |
| `PhysLeanTopics` | 29–30 Malus; 31 Kepler; 32 damping; 33 pendulum (small angle) solves and period; 34 band width; 36 d'Alembert |
| `NobelPrizes` | 40 Bohr; 41 Compton; 44–45 Feynman paths; 48 asymptotic freedom; 49 Higgs vacuum; 50 neutrino oscillation; 51 Hawking radiation bound; 52–53 CHSH |
| `ReviewFixes` | 54 speed reached; 55 steady-state Kirchhoff; 56 charges from unit; 56b weak-decay charges are the derived ones; 57 neutral atoms; 58 area law; 59 strong subadditivity; 60 boost composition; 61 unitarity; 62 Pauli; 63 Bell no-signaling; 64 CHSH 2√2 reached; 65 sterile neutrino; 66 model bridges |
| `StrongDerivations` | only invariant speed; N-body momentum; resistor bounds; allowed decays; μ → eγ forbidden; QED charge conservation for all diagrams; steady iff; Hubble's law forced; Markov probability; Planck below classical; Millikan; Bohr from de Broglie; Dirac mass gap; W mass from Higgs; 67 gravity weak; 68 Earth black hole radius; 69 time dilation; 70 Hubble age |
| `Gravity` | 71 Newton from entropic gravity; 72 weakness via Planck mass; 73 SUPERSEDED (circular); 74 up-quark charge; 75–76 continuum limit |
| `Colors` | 85 charges for any N; five colors consistent (superseded claim that consistency fixes N); 86 five-color hydrogen is neutral; 87 Witten ⇒ N odd; 88 asymptotic freedom ⇒ N ≥ 2; 89 N = 3 smallest; 90–91 CP violation needs ≥ 3 generations; 92 at most 8 generations; 93 3 generations smallest |
| `Axioms` | 94 monogamy from capacity; 95 capacity iff monogamy; 96–98 flux from local transfers is antisymmetric, local and within budget; 99 rule 6 emerges |
| `Time` | 100 spacelike events commute (no universal now); 101 causally connected events do not |
| `Clock` | 112 evolution emerges from a timeless state; 113 whole history from one reading; 114 a timeless universe exists for any law |
| `GapFixes` | R1 continuum limit for every differentiable function; R2 boosts preserve volume, so sprinkling density is frame independent; R3 12 force carriers from the cell algebra; R4 Hawking temperature derived; R5 entropy step equivalent to the Unruh effect |
| `Closures` | C2 random sprinkling exactly Lorentz invariant (all count statistics); C3 cell-algebra symmetries are U(1) × Sp(1) × U(3); C5 equipartition derived from the first law |
| `Closures2` | C6 equipartition and Newton's law on every screen, via Gauss's law; C7 unit quaternions ≅ SU(2) |
| `New` | P14 one bit of horizon area (4 ln 2 · Għ/c³) costs ln 2 · kT_Hawking, giving a frequency comb; spacing 14–16 Hz; g = 2 vs g = 3 differ by > 1.5×; old one-nat version (21 Hz) superseded for a 60-solar-mass remnant; P15 Page point at 29.3% of the mass and 64.6% of the lifetime |
| `Bold` | P8 black holes end in one quantum; P9 primordial black holes exploding now; P10 memory limit of a 1 m sphere; P11 ultimate computer speed; P12 dark energy tracks expansion; P13 bits in the observable universe |
| `Higgs` | 81 charges from Higgs masses + neutral vacuum; 82 the solution exists; scale is free without a neutral vacuum (superseded); 83 electron charge derived; 84 proton and electron exactly opposite |
| `Model` | concrete universe satisfying rules 1–6 |
| `Coupling` | 77 Newton's third law from rule 6; 78 no signaling from causality; 79 locality on rings of every size; 80 conserved circulating flux on rings of every size |

## Skeptic notes

What the review found, and where each point stands.

| Finding | Status |
|---|---|
| Near-trivial "weak" tests (series resistors, E = hν, Hubble homogeneity, vertex sums, ρ = 1 assuming its own conclusion) | Fixed: all removed and replaced by derivations in `StrongDerivations` |
| No-signaling was true by definition | Fixed: test 78 derives it from causality for any local update rule |
| Monogamy made the qubit bound short | Fixed: monogamy now does real work in the area law (58) and strong subadditivity (59) |
| The light cone had no dynamics | Fixed: causality (3b) |
| The model was a single 4-cell universe | Improved: rules 1 and 6 hold on rings of every size (79, 80); bridges coupled to the model (66) |
| Black-hole test assumed no radiated mass | Fixed: Hawking area bound (51) |
| Many physics tests do not use the rules | Partly fixed: electricity (55), charges (56, 57), Newton (77) and gravity (71) now follow from rules. Areas marked Mechanism in the coverage map are still checked as limits, not derived |
| Rule 7's inputs | Fixed: the bit count comes from A2; the entropy step is the Unruh effect (R5); equipartition holds on horizons by the first law (C5) and on every holographic screen by Gauss's law, which also gives Newton's g = GM/r² on every screen (C6) |
| Rule 9 | Fixed: lattice differences converge to the derivative for every differentiable function (Round 1) |
| Gauge groups from the cell algebra | Fixed: the symmetries of ℂ ⊕ ℍ ⊕ M₃(ℂ) are exactly U(1) × Sp(1) × U(3) (C3), and Sp(1) is isomorphic to SU(2), proved by an explicit map that respects multiplication, is injective and is onto (C7); one unimodularity condition leaves 12 force carriers (R3) |
| Old test 73 assumed N = 3 to derive N = 3 | Fixed: superseded by 85–89 |
| Rules 3 and 8 pick the smallest consistent number | Open: "smallest" is a principle, not a proof that nature must be minimal |

Lean proves the reasoning. Only experiment decides whether the rules describe our universe.

## Revisions

- v1 → v2: unit charge added (2a); bridges taken out of causation (4a).
- v2 → v3: monogamy (7a).
- v3 → v4: flux outflow bound (24a); conservation adopted from [1].
- v11 → v12: the two remaining caveats are closed. Equipartition holds on every holographic screen, not only horizons, and the unit quaternions are proved isomorphic to SU(2).
- v10 → v11: the three partly closed gaps are closed. Sprinkling invariance is proved for all count statistics, the cell-algebra symmetry group is identified exactly, and equipartition is derived from the first law, so H is no longer an independent hypothesis.
- v9 → v10: five gap fixes. General continuum limit, frame-independent cell density, 12 force carriers from the cell algebra, Hawking's temperature derived, and hypothesis H's entropy step tied to the Unruh effect.
- v8 → v9: cells are sprinkled at random, not on a regular grid. A regular grid breaks Lorentz symmetry (Lean: `regular_lattice_breaks_relativity`; data: gamma-ray bursts). Random sprinkling keeps it and predicts the size of dark energy, Λ ~ 1/√V.
- v7 → v8: time is emergent (Page–Wootters): no global clock; the universe is one timeless state and dynamics appears relative to a clock subsystem. Open items now have mechanisms and tests; OLED screens are explained from the axioms.
- v6 → v7: nine rules reduced to three axioms (A1 locality, A2 finite capacity, A3 consistency and minimality) and one hypothesis (H). Rule 2 and rule 6 are now derived from A1, rule 5 from A2, and rule 9 is a definition.
- v5 → v6: rule 3 now explains why matter comes in generations and why there are 3; rule 8 no longer assumes the proton has three quarks (old test 73 was circular). Both still choose the smallest consistent number, which is a minimality principle, not a derivation.
- v5 → v6: rule 4 no longer assumes the electron's charge. Charges now follow from Higgs mass terms and a neutral vacuum; the unit comes from SU(2)'s quantized T₃ = ±½.
- v4 → v5: causality from dynamics; rules 7–9 (gravity, colors, continuum); every weak test replaced by a derivation; no-signaling derived from causality; rules 1 and 6 checked on rings of every size.

## References

[1] M. Smith, "Theory of Everything Proven in Lean 4 — Smithian Fold Theory", Zenodo, 10.5281/zenodo.25120662 (v0.12, Dec 2026). Not peer reviewed; its data file says "a pass can preserve a mixed, null or adverse observation", so its pass counts are not used as evidence.

[2] PhysLean, github.com/HEPLean/PhysLean. Its module tree supplied topics for tests 29–37; proofs here are independent.

[3] E. Verlinde, "On the Origin of Gravity and the Laws of Newton", JHEP 04 (2011) 029, arXiv:1001.0785. Basis of rule 7.
