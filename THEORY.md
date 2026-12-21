# Theory v7 and test ledger

Every claim is a Lean theorem. GREEN = proved. SUPERSEDED = an earlier version Lean disproved (the counterexample is itself a proved theorem, kept as a regression test). Nothing is failing.

## The theory in one sentence

The universe is a network of tiny quantum cells that only talk to their neighbors. Space, time, the speed of light and conservation laws come out of that network, entanglement (ER bridges) gives space its shape, and gravity is the statistics of the information those bridges carry.

## Axioms: three, plus one hypothesis

| Axiom | Statement |
|---|---|
| **A1 Locality** | The universe is cells on a graph. Each tick, a cell updates from itself and its linked neighbors only. |
| **A2 Finite capacity** | Each cell is a qubit, so it holds at most one bit of entanglement. |
| **A3 Consistency and minimality** | The quantum gauge theory on the cells is anomaly free, masses come from one Higgs field, the vacuum is electrically neutral, and nature uses the smallest content that is consistent. |
| *H Entropic gravity* (hypothesis) | Energy in a region is shared by equipartition over its bits, and moving a mass by Δx changes entropy by 2πkmcΔx/ħ. Not yet derived from A1–A3. |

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

## Coverage map: how each area of physics fits

**Derived** = proved from the rules in Lean. **Mechanism** = a rule explains it and the key relation is proved, but not the full derivation. **Open** = not yet explained.

| Area | Status | Explanation in the theory | Tests |
|---|---|---|---|
| Space | Mechanism | Space is the network: distance = number of links, shortened by bridges (rules 1, 2). | 3, 4c |
| Time | Derived | Time is the count of ticks; nothing exists between ticks (rule 1). | 3b, 18, 54 |
| Speed of light | Derived | One hop per tick is the most any update rule allows, and it is reached (rule 1). | 3, 3b, 54 |
| Special relativity | Mechanism | The light cone comes from rule 1; boosts, velocity addition and E² = p² + m² are the continuum description (rule 9). Exact Lorentz symmetry on a lattice is open. | 8, 25, 60, S-invariant |
| Newton's laws | Derived | Equal and opposite forces are rule 6's antisymmetric flux applied to momentum. | 9b, 27, 77, S-Nbody |
| Waves, oscillators, orbits | Derived / mechanism | Lattice waves are exact (54); continuum waves follow by rule 9. Orbits follow from rule 7's Newton's law. | 26, 31–33, 36 |
| Electricity | Derived | Charge flow is rule 6; Kirchhoff's current law is derived (55). | 10a, 28, 55, S-resistors |
| Electromagnetism (force) | Mechanism | The U(1) part of the gauge group from rule 3; Coulomb's law is the continuum force. | 10a |
| Weak force | Derived | Charges from rules 3–4 (Higgs, 81–84); beta decay conserves charge and lepton numbers; the W mass from the Higgs. | 11a, 11b, S-decays, S-W-mass |
| Strong force | Derived | 3 colors as the smallest consistent choice (rule 8); asymptotic freedom with 6 quarks. | 48, 74, 85–89 |
| Gravity | Derived | Entropic force from rule 7 gives Newton's law. | 71 |
| Why gravity is weak | Derived | Its strength is (m / m_Planck)², and particles are ~10¹⁹ times lighter than the Planck mass. | 67, 72 |
| Black holes | Mechanism | A region whose bits are saturated (rule 7). Size r = 2GM/c², time stops at the horizon, horizon area never shrinks. | 51, 68, 69 |
| Big Bang | Mechanism | Hubble's law is forced by homogeneity; running it back gives an age of ~14 billion years. | 70, S-Hubble |
| Quantum mechanics | Derived | Unitary updates keep probability; interference from sum over paths; Pauli exclusion; Bell violation. | 44, 45, 52, 53, 61, 62, 64 |
| Thermodynamics | Mechanism | Entropy is bridge counting (rule 5); Planck's law tames the ultraviolet catastrophe. | 5–7b, 58, 59, S-Planck |
| Number of colors and generations | Derived (with minimality) | 3 colors: smallest odd, asymptotically free N. 3 generations: smallest number with CP violation. | 87–93 |
| Particle masses | Open | No rule predicts the electron or quark masses yet. | — |
| Fine-structure constant | Open | Not predicted. A band match alone is not evidence (12b). | 12a, 12b |
| Dark matter, dark energy | Open | Not addressed. | — |
| Einstein's field equations | Open | Rule 7 gives Newton's limit, not the full curved-spacetime equations. | — |
| Why the universe began | Open | Rule 1 describes ticks, not why the first tick happened. | — |

### The four forces in this theory

- **Gravity:** not a force carried by a particle, but the tendency of information to spread out (rule 7). It is weakest because ordinary particles are far lighter than the Planck mass.
- **Electromagnetism:** the U(1) symmetry of each cell's internal state. Charge is conserved because flux is antisymmetric (rule 6).
- **Weak force:** the SU(2) symmetry. It changes one quark flavor into another (beta decay) and conserves charge and lepton numbers.
- **Strong force:** the SU(3) symmetry with exactly 3 colors (rule 8). It gets weaker at short distances (asymptotic freedom), which is why quarks behave almost freely inside protons.

Gauge groups as symmetries of the cell's internal algebra is a hypothesis; Lean checks its consequences (anomalies, charges, colors), not the algebra itself.

### Space, time, black holes and the Big Bang

- **Space** is the pattern of links between cells. Bridges make entangled cells "close" without letting signals pass.
- **Time** is the sequence of ticks. Causality (3b) means the future of a cell depends only on its past light cone.
- **Black holes** form when a region holds as many bits as its surface allows. Near the horizon, clocks slow and stop (69); merging black holes never lose horizon area (51).
- **The Big Bang:** the same expansion law is seen from every galaxy (S-Hubble), so running it backwards puts everything together about 1/H₀ ≈ 14 billion years ago (70).

## Test log (by file)

| File | Tests |
|---|---|
| `Basic` | 1: one SM generation anomaly free (6 conditions + control); G-min: the generation is minimal |
| `Hypercharge` | 2a SUPERSEDED; 2b charges unique |
| `Substrate` | 3 light cone; 3b causality; 4a SUPERSEDED; 4b no signaling; 4c geometry |
| `Entropy` | 5 S(A) = S(Aᶜ); 6 subadditivity, S(∅) = 0; 7a SUPERSEDED; 7b qubit bound |
| `Classical` | 8a interval; 8b velocity addition; 9b constant force; 10a Coulomb third law; 11a charges; 11b beta charge; 11d decay law; 11e half-life |
| `Zenodo` | 12a preprint α in band; 12b smaller fraction also in band; 13a conservation; 13b SUPERSEDED |
| `Flux` | 14 no self flux; 15 Gauss; 16 Kirchhoff current; 17–18 conservation; 20 superposition; 21 time reversal; 22 sealed region; 23 isolated cell; 24a SUPERSEDED; 24b non-negative charge |
| `More` | 0 1 + 1 = 2; 25 E² − p² = m²; 26 oscillator energy; 27 elastic collision swap; 28 Kirchhoff voltage |
| `Topics` | 29–30 Malus; 31 Kepler; 32 damping; 33 pendulum (small angle) solves and period; 34 band width; 36 d'Alembert |
| `Nobel` | 40 Bohr; 41 Compton; 44–45 Feynman paths; 48 asymptotic freedom; 49 Higgs vacuum; 50 neutrino oscillation; 51 Hawking radiation bound; 52–53 CHSH |
| `Fixes` | 54 speed reached; 55 steady-state Kirchhoff; 56 charges from unit; 56b weak-decay charges are the derived ones; 57 neutral atoms; 58 area law; 59 strong subadditivity; 60 boost composition; 61 unitarity; 62 Pauli; 63 Bell no-signaling; 64 CHSH 2√2 reached; 65 sterile neutrino; 66 model bridges |
| `Strong` | only invariant speed; N-body momentum; resistor bounds; allowed decays; μ → eγ forbidden; QED charge conservation for all diagrams; steady iff; Hubble's law forced; Markov probability; Planck below classical; Millikan; Bohr from de Broglie; Dirac mass gap; W mass from Higgs; 67 gravity weak; 68 Earth black hole radius; 69 time dilation; 70 Hubble age |
| `Explain` | 71 Newton from entropic gravity; 72 weakness via Planck mass; 73 SUPERSEDED (circular); 74 up-quark charge; 75–76 continuum limit |
| `Colors` | 85 charges for any N; five colors consistent (superseded claim that consistency fixes N); 86 five-color hydrogen is neutral; 87 Witten ⇒ N odd; 88 asymptotic freedom ⇒ N ≥ 2; 89 N = 3 smallest; 90–91 CP violation needs ≥ 3 generations; 92 at most 8 generations; 93 3 generations smallest |
| `Axioms` | 94 monogamy from capacity; 95 capacity iff monogamy; 96–98 flux from local transfers is antisymmetric, local and within budget; 99 rule 6 emerges |
| `Higgs` | 81 charges from Higgs masses + neutral vacuum; 82 the solution exists; scale is free without a neutral vacuum (superseded); 83 electron charge derived; 84 proton and electron exactly opposite |
| `Model` | concrete universe satisfying rules 1–6 |
| `Coupling` | 77 Newton's third law from rule 6; 78 no signaling from causality; 79 locality on rings of every size; 80 conserved circulating flux on rings of every size |

## Skeptic notes

What the review found, and where each point stands.

| Finding | Status |
|---|---|
| Near-trivial "weak" tests (series resistors, E = hν, Hubble homogeneity, vertex sums, ρ = 1 assuming its own conclusion) | Fixed: all removed and replaced by derivations in `Strong` |
| No-signaling was true by definition | Fixed: test 78 derives it from causality for any local update rule |
| Monogamy made the qubit bound short | Fixed: monogamy now does real work in the area law (58) and strong subadditivity (59) |
| The light cone had no dynamics | Fixed: causality (3b) |
| The model was a single 4-cell universe | Improved: rules 1 and 6 hold on rings of every size (79, 80); bridges coupled to the model (66) |
| Black-hole test assumed no radiated mass | Fixed: Hawking area bound (51) |
| Many physics tests do not use the rules | Partly fixed: electricity (55), charges (56, 57), Newton (77) and gravity (71) now follow from rules. Areas marked Mechanism in the coverage map are still checked as limits, not derived |
| Rule 7's inputs | Partly fixed: the bit count comes from A2; equipartition and the entropy step remain hypothesis H |
| Rule 9 | Open: checked on polynomials; general convergence (Taylor) not proved |
| Gauge groups from the cell algebra | Open: a hypothesis; only its consequences are checked |
| Old test 73 assumed N = 3 to derive N = 3 | Fixed: superseded by 85–89 |
| Rules 3 and 8 pick the smallest consistent number | Open: "smallest" is a principle, not a proof that nature must be minimal |

Lean proves the reasoning. Only experiment decides whether the rules describe our universe.

## Revisions

- v1 → v2: unit charge added (2a); bridges taken out of causation (4a).
- v2 → v3: monogamy (7a).
- v3 → v4: flux outflow bound (24a); conservation adopted from [1].
- v6 → v7: nine rules reduced to three axioms (A1 locality, A2 finite capacity, A3 consistency and minimality) and one hypothesis (H). Rule 2 and rule 6 are now derived from A1, rule 5 from A2, and rule 9 is a definition.
- v5 → v6: rule 3 now explains why matter comes in generations and why there are 3; rule 8 no longer assumes the proton has three quarks (old test 73 was circular). Both still choose the smallest consistent number, which is a minimality principle, not a derivation.
- v5 → v6: rule 4 no longer assumes the electron's charge. Charges now follow from Higgs mass terms and a neutral vacuum; the unit comes from SU(2)'s quantized T₃ = ±½.
- v4 → v5: causality from dynamics; rules 7–9 (gravity, colors, continuum); every weak test replaced by a derivation; no-signaling derived from causality; rules 1 and 6 checked on rings of every size.

## References

[1] M. Smith, "Theory of Everything Proven in Lean 4 — Smithian Fold Theory", Zenodo, 10.5281/zenodo.25120662 (v0.12, Dec 2026). Not peer reviewed; its data file says "a pass can preserve a mixed, null or adverse observation", so its pass counts are not used as evidence.

[2] PhysLean, github.com/HEPLean/PhysLean. Its module tree supplied topics for tests 29–37; proofs here are independent.

[3] E. Verlinde, "On the Origin of Gravity and the Laws of Newton", JHEP 04 (2011) 029, arXiv:1001.0785. Basis of rule 7.
