# Theory v14 and test ledger

Every claim here is a Lean theorem. GREEN means proved. SUPERSEDED means an earlier version that Lean showed was wrong; the counterexample is itself a proved theorem and stays in the repo as a regression test. No test is failing.

## The benchmark

`ToEBenchmark/Spec.lean` is a test suite for any theory of everything. A `Candidate` lists what the theory must output and `Passes` lists ten tests. `EmergentPhysics.PassesBenchmark.ours_passes` proves this theory passes all ten. The suite also proves that a quarks-only charge assignment, any local hidden-variable theory and a four-color theory fail.

## Summary

The universe is a network of quantum cells, each affected only by its neighbors. Space, time, light speed and conservation laws come out of that network. Entanglement between cells shapes space without carrying signals. Gravity is the thermodynamics of the bits the cells hold.

## Axioms

| Axiom | Statement |
|---|---|
| A1 Locality | The universe is a set of cells, each interacting directly with only a few others. No space or time is assumed: neighbors are defined by direct interaction, distance is hop count on the interaction graph, and space is that graph at large scales. A cell's state is constrained only by itself and its neighbors. The Lorentz result (C2) additionally takes the graph to be a Poisson sprinkling into a flat background, proved in 1+1D; deriving dimension and smoothness from the graph alone is open. There is no external clock: the universe is one timeless state, and time emerges inside it. |
| A2 Finite capacity | Each cell is a qubit, so it shares at most one bit of entanglement. |
| A3 Consistency and minimality | The gauge theory on the cells has no anomalies, masses come from one Higgs field, the vacuum is electrically neutral, and nature uses the smallest content consistent with these. |
| A4 Cell algebra (no longer an input, v23) | ℂ ⊕ ℍ ⊕ M₃(ℂ) was assumed up to v22. Now the gauge group is picked by rule 3's fewest-states principle (121, 121b) within U(1) × SU(2) × SU(N) and SU(5), and this algebra is a check: its symmetries, cut by anomaly freedom (C3, 115), give that group. |
| Premise: second law | Equilibrium horizons maximize entropy (116, 123). |
| Scale: cell area ℓ² | The only dimensionful input. Fixes G by ℓ² = 4 ln 2 · Għ/c³ (123). |

Assumption H (used by R4b and N1 to N4): each horizon cell holds one full bit, so A2 is saturated on a horizon, at one bit per 4 ln 2 Planck areas. This matches the Bekenstein-Hawking entropy S = A/4 in nats.

Gravity follows Jacobson (1995): δQ = T dS on local horizons, with the Unruh temperature and full horizon cells, gives Einstein's equations and fixes G by the cell area (123). The Jacobson step and the Unruh temperature are cited inputs. The earlier entropic step (Verlinde, R5) is superseded. Equipartition follows from the first law with entropy proportional to area (C5, C6). These take standard quantum field theory and thermodynamics as given.

## How strong each result is

Results fall into four kinds, and the coverage map below labels each area with one.

- Rules: follows from A1 to A3 and mathematics alone.
- Rules + A4: also uses the assumed cell algebra.
- Rules + physics: follows from the axioms together with standard results (thermodynamics, quantum field theory, Hawking's formula) taken as given.
- Check: Lean confirms a textbook formula holds as stated. This shows the theory is consistent with known physics, not that it predicts it.
- Open: the theory has a mechanism but no derivation or number.

## The nine rules

Earlier versions of the theory had nine rules. Each is now an axiom or a theorem about the axioms.

| # | Rule | Source | Proof |
|---|---|---|---|
| 1 | Signals move at most one hop per step | A1 | light cone (3), causality (3b), speed reached (54), rings of every size (79) |
| 2 | No-signalling only: entanglement cannot signal (the ER = EPR geometry picture is not derived) | Derived from A1 | `Coupling.bob_cannot_signal` (78): under any local rule, a cell outside the light cone cannot be influenced. 4a shows that letting entanglement carry signals breaks causality |
| 3 | Matter comes in minimal anomaly-free generations, three of them | A3 | minimal generation (G-min), CP violation needs at least 3 (90, 91), at most 8 (92), 3 is smallest (93), a right-handed neutrino, if added, must have Y = 0 (65, conditional) |
| 4 | Higgs masses and a neutral vacuum fix all charges | A3 | 81 to 84 |
| 5 | Monogamy: a cell's entanglement with all others adds up to at most one bit | Reformulation of A2 (95 is an iff) | `Axioms.monogamy_from_capacity` (94) for whole bridges, equivalent to A2 (95); `fractional_monogamy` (95b) for entanglement split between several cells |
| 6 | Conservation: particle counts move only by transfers between neighbors | Derived from A1 | the net transfer is antisymmetric (96), local (97) and within budget (98), so each count is conserved and stays non-negative (99). Charge is the difference of the plus and minus counts, so it is conserved and can be negative |
| 7 | Gravity from horizon thermodynamics | A2 + second law + physics (Unruh, Jacobson) | Einstein's equations with G set by the cell area (123). Superseded route: Verlinde's entropy step and equipartition (71) |
| 8 | Three colors, the smallest consistent number | A3 | 85 to 89 |
| 9 | Continuum limit | Definition | names the large-scale behavior of the cells; checked in 75, 76, R1 |

Rule 5 assumes no cell is entangled with itself. Rule 6 assumes transfers are non-negative and run along links.

`Model.v4_consistent` and test 66 build one concrete universe that satisfies rules 1 to 6 at once, so A1 and A2 do not contradict each other.

## Predictions

See [PREDICTIONS.md](PREDICTIONS.md). The new ones (N1 to N4) are Rules + physics: inputs are Bekenstein-Mukhanov area quantization, full horizon cells (test 116, from the second law), the Hawking spectrum and ω = ΔM/ħ. They give g = 2.

## Coverage map: how each area of physics fits

| Area | Kind | How it fits | Tests |
|---|---|---|---|
| Space | Rules | Distance is the number of links between cells; entanglement shortens it without carrying signals | 3, 4c |
| Time | Rules | The universe is one static state. A clock subsystem's readings are correlated with the rest, and relative to them the rest obeys an exact evolution law. Events that cannot affect each other have no order | 3b, 100, 101, 112 to 114 |
| The first moment | Rules + assumption | A moment is a clock reading; assuming the clock is bounded and injective (beyond A2), there are at most 2^N readings, and a finite causal order has a minimal (not unique) element | 107, 107d |
| Speed of light | Rules | One hop per step is the most any local rule allows, and it is reached | 3, 3b, 54 |
| Special relativity | Rules (1+1D only) | Boosts preserve volume, so Poisson cell counts look the same in every frame; C2 is proved only in 1+1D for Poisson count statistics | 8, 25, 60, R2, C2 |
| Newton's third law | Rules | Rule 6's antisymmetric transfer applied to momentum | 77, S-Nbody |
| Newton's second law, orbits, waves, Bernoulli | Check | Textbook results; Bernoulli is derived from Euler's equation, which is Newton's second law for a fluid and is taken as given | 9b, 26, 31 to 33, 36, `bernoulli` |
| Electric current | Rules | Charge flow is rule 6; Kirchhoff's current law follows | 10a, 28, 55 |
| Electromagnetism | Rules + A4 + physics | The U(1) factor of the gauge group; Coulomb's law is the continuum force | 10a |
| Weak force | Rules + A4 + physics | Charges from rules 3 and 4; beta decay conserves charge and lepton number; the W mass from the Higgs | 11a, 11b, S-decays, S-W-mass |
| Strong force | Rules + A4 + physics | Three colors (rule 8); asymptotic freedom with six quarks | 48, 74, 85 to 89 |
| Gravity | Rules + physics | Rule 7 gives Newton's law | 71, C6 |
| Why gravity is weak | Check | Its strength is (m/m_Planck)², and particles are about 10¹⁹ times lighter than the Planck mass. Why they are that light is open | 67, 72 |
| Black holes | Rules + physics | A region whose surface bits are full. Given H, Hawking's temperature follows from the bit count and the first law | 51, 68, 69, R4b |
| Big Bang | Check | Hubble's law is the only expansion law that looks the same from every galaxy; running it back gives about 14 billion years | 70, S-Hubble |
| Quantum mechanics | Check | Unitarity, interference, Pauli exclusion and the Bell violation hold as stated | 44, 45, 52, 53, 61, 62, 64 |
| Thermodynamics | Rules + physics | Entropy is entanglement counting (rule 5); Planck's law | 5 to 7b, 58, 59, S-Planck |
| Colors and generations | Rules | Minimality picks 3 of each | 87 to 93 |
| OLED screens | Check | Electron and hole recombine across an energy gap and emit one photon of the gap's color. The gap sizes are measured | 62, 108 to 111 |
| Atomic weights | Check | The nuclear mass formula gives iron-56 at 55.92 to 55.94 u (measured 55.9349) and gold's stable proton number as 79. Its form follows from a short-range force, Coulomb repulsion and Pauli exclusion; its five coefficients are measured | `iron_atomic_weight`, `gold_valley`, `stable_proton_number` |
| Avogadro's number | Check | Exact by definition since 2019; checked against the atomic mass unit | `avogadro_from_amu` |
| Particle masses | Open | m = y·v/√2 with v = 246 GeV; the top quark's y is about 1. The other y are not predicted | 102 |
| Fine-structure constant | Open | Fixed by the two electroweak couplings, whose values are not predicted | 12a, 12b, 103 |
| Dark matter | Allowed (PBHs) | Not explained. If a right-handed neutrino were added it would have Y = 0, but minimality adds none. Sterile keV dark matter is in any case strongly constrained by X-ray and Lyman-alpha data | 65, 104 (conditional) |
| Dark energy | Rules + physics | Cell-number fluctuations give Λ ~ 1/√V, within a factor of 3 (P2b, using the Hubble volume) of the measured value | 105, P2, P2b |
| Einstein's field equations | Open | Newton's law and the Friedmann equation are derived; the full tensor equations are not formalized | 71, 106 |

### The four forces

The three gauge forces below use A4, so they are Rules + A4, not rules alone.

- Gravity is not carried by a particle. It is the tendency of bits to spread out (rule 7), and it is weak because ordinary particles are much lighter than the Planck mass.
- Electromagnetism is the U(1) symmetry of each cell's internal state.
- The weak force is the SU(2) symmetry. It turns one quark flavor into another and conserves charge and lepton number.
- The strong force is SU(3) with three colors. It weakens at short distances, so quarks move almost freely inside protons.

The symmetries of the cell algebra ℂ ⊕ ℍ ⊕ M₃(ℂ) are exactly U(1) × Sp(1) × U(3) (C3), and Sp(1) is isomorphic to SU(2) (C7). That the cell carries this algebra is axiom A4, an assumption; Lean checks what follows from it.

### Black holes, the Big Bang and the first moment

- A black hole forms when a region holds as many bits as its surface allows. Near the horizon clocks slow (69); merging black holes never lose horizon area (51).
- The Big Bang: running Hubble's law backwards puts everything together about 1/H₀ ≈ 14 billion years ago (70).
- The first moment (107d): a moment is a clock reading, so different moments are different clock states. Assuming the clock is bounded and injective (an assumption beyond A2), it has at most N qubits, so at most 2^N states and finitely many moments. The causal order is a partial order, and a finite partial order has a minimal element (not necessarily unique). No direction of time is assumed. There is no moment before the first, because every moment is a clock state and none comes earlier. The first version (107b) assumed that earlier moments hold fewer records and is kept as superseded.

## How an OLED screen works in this theory

1. A3 gives the electron charge −1 and the electromagnetic force that holds it in molecules (83).
2. Pauli exclusion (62) puts electrons in separate levels, so a molecule has a filled top level and an empty one above it.
3. Levels are discrete (40), so the gap between them is a fixed energy.
4. An electron meets a hole, drops across the gap and emits one photon, conserving charge (110).
5. The color is λ = hc/E. Gaps of 2.7, 2.3 and 1.9 eV give blue, green and red (108); wider gaps give bluer light (111).

The gap sizes are measured properties of the molecules, not predictions.

## Test log

| File | Tests |
|---|---|
| `AnomalyCancellation` | 1 one Standard Model generation is anomaly free (6 conditions and a control); G-min the generation is minimal |
| `Hypercharge` | 2a SUPERSEDED; 2b charges unique |
| `Substrate` | 3 light cone; 3b causality; 4a SUPERSEDED; 4b no signaling; 4c geometry |
| `Entropy` | 5 S(A) = S(Aᶜ); 6 subadditivity, S(∅) = 0; 7a SUPERSEDED; 7b qubit bound |
| `Classical` | 8a interval; 8b velocity addition; 9b constant force; 10a Coulomb third law; 11a charges; 11b beta-decay charge; 11d decay law; 11e half-life |
| `Saturation` | 116 horizon cells are full: rule 2 plus the second law replace input H |
| `MinimalGroup` | 117, 117b (check, cited Cartan classification) SU(2) is the smallest simple algebra, SU(3) the smallest with complex representations; 118 to 118g (proved) SU(2) traces are real, SU(n) has a complex fundamental iff n ≥ 3, SU(1) trivial, SU(2) non-abelian; 119 to 119c (proved) SO and Sp defining representations have real trace, complex SO spinors need dimension at least 15 |
| `ClockCausality` | 120 causality holds relative to an internal clock; the step count is a clock reading |
| `Dimension` | 122 half of all 2D orders relate a given pair; 122b, 122c Myrheim-Meyer fraction 1/2 in 2D, 1/10 in 4D |
| `Jacobson` | 123 Einstein's equations from horizon thermodynamics, G fixed by the cell area; 123c the Raychaudhuri step integrated; 123d the Unruh spectrum is exactly Planck; 123g to 123i the Raychaudhuri equation from geodesic deviation; 123j, 123k the mode form from the accelerated path; 123e, 123f the horizon continuation (−1)^(iw) = e^(−πw) gives the Bogoliubov ratio; 123b proved core: a symmetric tensor vanishing on all null vectors is a multiple of the metric (3+1D) |
| `Sites` | 124 a field site needs at least 90 cells; 124b spacing at least 4.48 cells; 124c fewest states is cheapest information; 124d relic threshold; 124e last quantum fits with fermions alone |
| `QuantumLink` | 125 Gauss's law preserved by hopping; 125b flux stays one qubit; 125c charge conserved; 126, 126b the same on any finite cell graph; 127, 127b SU(N) hopping and Wilson loops gauge invariant; 128, 128b rishon links finite (SU(3) 20 states, SU(2) 6) |
| `Electroweak` | 129 photon massless; 129b Z mass; 129c m_W²/m_Z² = cos²θ_W; 130 to 130c LLHH is the unique dimension-5 term, bare νν forbidden |
| `Unimodular` | 115 with minimal content only hypercharge is an anomaly-free U(1), so rule 3 turns U(3) into SU(3); 115b hypercharge itself passes |
| `OpenProblems` | 102 top Yukawa near 1; 103 α from electroweak couplings; 104 a right-handed neutrino, if added, has Y = 0 (conditional); 105 vacuum energy accelerates expansion; 106 Friedmann equation; 107 a finite past has a first event; 107b SUPERSEDED (records-based); 107c first moment for record-ordered sets; 107d first moment from clock capacity |
| `OLED` | 108 red, green and blue emitters are visible; 109 gap window; 110 recombination conserves charge; 111 wider gap is bluer |
| `Everyday` | Bernoulli from Euler's equation; faster flow means lower pressure; Avogadro from the atomic mass unit; helium-4 near a whole number; water molar mass; chlorine average; A2 bit limit for a 1 cm² chip; 10⁶⁶ < 10¹¹ · 2²⁰⁰ (arithmetic); Moore's limit from the chip bound; valley of stability; gold's proton number; iron-56 atomic weight |
| `SmithianFoldPreprint` | 12a preprint α in band; 12b a smaller fraction is also in band; 12c any constant has a close fraction; 13a conservation; 13b SUPERSEDED |
| `Flux` | 14 no self flux; 15 Gauss; 16 Kirchhoff current; 17, 18 conservation; 20 superposition; 21 time reversal; 22 sealed region; 23 isolated cell; 24a SUPERSEDED; 24b non-negative counts |
| `Textbook` | 0 1 + 1 = 2; 25 E² − p² = m²; 26 oscillator energy; 27 elastic collision; 28 Kirchhoff voltage |
| `PhysLeanTopics` | 29, 30 Malus; 31 Kepler; 32 damping; 33 pendulum; 34 band width; 36 d'Alembert |
| `Mirror` | M1 to M7e: Greene-Plesser mirror of the quintic (126 monomials, h²¹ = 101, c₁ = 0, χ = −200, mirror h²¹ = 1, invariance criterion, Batyrev lattice counts giving (1, 101) and (101, 1)); only Batyrev's formula is cited |
| `NobelPrizes` | 40 Bohr; 41 Compton; 44, 45 Feynman paths; 48 asymptotic freedom; 49 Higgs vacuum; 50 neutrino oscillation; 51 Hawking area bound; 52, 53 CHSH |
| `ReviewFixes` | 54 speed reached; 55 steady-state Kirchhoff; 56 charges from unit; 56b weak-decay charges; 57 neutral atoms; 58 area law; 59 strong subadditivity; 60 boost composition; 61 unitarity; 62 Pauli; 63 Bell no-signaling; 64 CHSH 2√2 reached; 65 a right-handed neutrino, if added, has Y = 0 (conditional); 66 model entanglement |
| `StrongDerivations` | only invariant speed; N-body momentum; resistor bounds; allowed decays; μ → eγ forbidden; QED charge conservation; steady iff; Hubble's law forced; Markov probability; Planck below classical; Millikan; Bohr from de Broglie; Dirac mass gap; W mass from Higgs; 67 gravity weak; 68 Earth as a black hole; 69 time dilation; 70 Hubble age |
| `Gravity` | 71 Newton from entropic gravity; 72 weakness via Planck mass; 73 SUPERSEDED (circular); 74 up-quark charge; 75, 76 continuum limit |
| `Colors` | 85 charges for any N; five colors consistent (superseded claim that consistency alone fixes N); 86 five-color hydrogen is neutral; 87 Witten anomaly makes N odd; 88 asymptotic freedom makes N ≥ 2; 89 N = 3 smallest; 90, 91 CP violation needs 3 generations; 92 at most 8; 93 3 is smallest |
| `Axioms` | 94 monogamy from capacity; 95 capacity iff monogamy; 95b monogamy with shared entanglement; 96 to 98 local transfers are antisymmetric, local and within budget; 99 rule 6 follows |
| `Time` | 100 spacelike events commute; 101 causally connected events do not |
| `Clock` | 112 evolution from a timeless state; 113 whole history from one reading; 114 a timeless universe exists for any law |
| `GapFixes` | R1 continuum limit for every differentiable function; R2 boosts preserve volume; R3 12 force carriers from the cell algebra; R4 SUPERSEDED (one unit per Planck area); R4b Hawking temperature with one bit per 4 ln 2 Planck areas (H); R5 the assumed entropy step is consistent with the Unruh effect |
| `Closures` | C2 Poisson sprinkling counts are Lorentz invariant in 1+1D; C3 (given A4) cell-algebra symmetries are U(1) × Sp(1) × U(3); C5 equipartition from the first law |
| `Closures2` | C6 equipartition and Newton's law on every screen; C7 unit quaternions ≅ SU(2) |
| `Bold` | P8 SUPERSEDED (area, not bits); P9 primordial black holes exploding now; P10 memory limit of a 1 m sphere; P11 computing limit; P12 dark energy tracks expansion; P13 bits in the observable universe |
| `New` | one-nat comb SUPERSEDED (21 Hz); N1 one-bit comb, 14 to 16 Hz; g = 2 against g = 3; N2 lightest black hole 0.235 Planck masses, also from P8 directly; N3 mass ladder; N4 fourth line nearest the thermal peak, against every other line; Page point at 29.3% of the mass and 64.6% of the lifetime |
| `Higgs` | 81 charges from Higgs masses and a neutral vacuum; 82 the solution exists; free scale without a neutral vacuum (superseded); 83 electron charge; 84 proton and electron exactly opposite |
| `Model` | a concrete universe satisfying rules 1 to 6 |
| `Coupling` | 77 Newton's third law from rule 6; 78 no signaling from causality; 79 locality on rings of every size; 80 conserved circulating flux on rings of every size |

## Skeptic notes

| Finding | Status |
|---|---|
| Near-trivial tests (series resistors, E = hν, Hubble homogeneity, vertex sums, a test assuming its own conclusion) | Removed and replaced by derivations in `StrongDerivations` |
| No-signaling was true by definition | Test 78 derives it from causality for any local rule |
| The model was a single 4-cell universe | Rules 1 and 6 hold on rings of every size (79, 80) |
| Many physics tests do not use the rules | Partly fixed: electricity (55), charges (56, 57), Newton's third law (77) and gravity (71) now follow from the rules. Areas marked Check are still consistency checks |
| Old test 73 assumed three colors to derive three colors | Superseded by 85 to 89 |
| Docs said entanglement could be split between cells, but Lean only covered whole bridges | Fixed by 95b |
| Line N4 was compared only with lines 3 and 5 | Now proved against every n |
| "Earlier means fewer records" was assumed | Replaced by 107d, which uses only clock capacity |
| P14 and P8 confused nats with bits | Both corrected and the old versions kept as superseded |
| The predictions were made by others first | They are now listed as reproduced results; only N1 to N4 are presented as new |
| Rules 3 and 8 pick the smallest consistent number | Open: minimality is a principle, not a proof |
| Gravity and black holes use standard thermodynamics and QFT | Open: these are labeled Rules + physics, not Rules |
| The cell algebra ℂ ⊕ ℍ ⊕ M₃(ℂ) was used as if derived | Now stated as axiom A4; gauge results relabeled Rules + A4 |
| R5 was described as deriving the entropy step | Reworded: the step is a hypothesis consistent with Unruh |
| R4 used one unit per Planck area, N1 and N2 one bit per 4 ln 2 | R4 superseded by R4b; H stated explicitly |
| "Sterile neutrino is dark matter" | Removed: 65 and 104 are conditional, dark matter is Open |
| C2 covers only 1+1D Poisson counts | Stated. The per-step update is not a global time: the step is the reading of an internal Page-Wootters clock, and causality holds relative to it (test 120). Still open: showing that different choices of clock subsystem give consistent slicings. |
| 107d needs a bounded injective clock | Stated as an assumption beyond A2; the moment is minimal, not unique |
| N4 "brightest" | Reworded to nearest the Wien peak; brightness is not proved |
| Comb non-detection as a falsifier | Line width computed (N1b, N1c): rate over spacing ≈ 0.17 at every mass, photons only, no greybody |

Lean proves the reasoning is valid. Whether the rules describe our universe is for experiment to decide.

## Revisions

- v13 to v14: cell algebra made explicit as axiom A4 and gauge results relabeled Rules + A4; entropic step stated as a hypothesis; one bit density chosen (H: one bit per 4 ln 2 Planck areas), R4 superseded by R4b; N1 to N4 inputs listed and "forces g = 2" replaced by "gives g = 2 given H"; neutrinos Majorana, tests 65 and 104 conditional, dark matter Open; C2 limited to 1+1D Poisson counts; 107d assumptions stated; rules 2 and 5 relabeled; N4 is nearest the Wien peak; falsifiers for the comb and Λ made precise; Λ accuracy stated as a factor of 1000; Moore's limit linked to the chip bound; N2 proved from P8; theorem count script added.
- v14 to v15: rule 1 restated as an interaction graph (no space or time assumed); U(3) to SU(3) derived from anomaly freedom (115, 115b); input H derived from rule 2 and the second law (116); A4 partly reduced to a minimality check against Cartan's classification (117, 117b). Remaining assumption: one gauge factor of each of three kinds.
- v15 to v16: within the SU(n) family, the minimality of SU(2) and SU(3) is proved from scratch (118 to 118g); only the cross-family comparison still cites Cartan.
- v16 to v17: orthogonal and symplectic families handled (119 to 119c). Cited: completeness of the classification and the exceptional algebras. Open: why one gauge factor of each of three kinds.
- v36 to v37: the 9-state rival checked with its real Yukawa couplings, so it is genuine (121e, 121f). It has no CP phase (121g) but an SU(2)-anomalous global charge (121h). Asking for matter over antimatter excludes one copy, not two: 18 states with 2 phases, fewer than the Standard Model's 45 (121i). The smallest-representation assumption stays.
- v35 to v36: fewest states alone fails, a 9-state colourless theory with an SU(2) triplet passes every test (121c, 121d); repaired by asking for the smallest representation per field first, a stated assumption.
- v34 to v35: comb resolvability shown without Page's numbers (N1i); CI checks for sorry and a stale theorem count.
- v33 to v34: photon greybody derived from the photon sphere (N1f to N1h), matching Page within a few percent.
- v32 to v33: N1 clarified as absorption lines, not quasinormal tones; area steps of this theory, Hod and Maggiore shown distinct (N1e).
- v31 to v32: the Unruh mode form derived from the accelerated observer's path (123j, 123k); the Unruh temperature has no cited step.
- v30 to v31: linearized and full Raychaudhuri equation derived from geodesic deviation (123g to 123i).
- v29 to v30: Bogoliubov ratio from the horizon continuation (123e, 123f); Weinberg operator unique (130 to 130c).
- v28 to v29: Unruh's Planck form proved from Bogoliubov relations (123d); electroweak boson masses (129 to 129c).
- v27 to v28: rishon links make non-abelian links finite (128, 128b); Raychaudhuri step integrated (123c); cells make no primordial black holes (D4).
- v26 to v27: SU(2) and SU(3) gauge invariance on cell links (127, 127b); Jacobson's algebraic core proved in 3+1D (123b).
- v25 to v26: the U(1) gauge field runs on any finite cell graph, including the random graph of rule 1 (126, 126b).
- v24 to v25: U(1) quantum link model on the cells (125 to 125c); frame-dependent cutoff results superseded (N2c, 124d, 124e); no-dispersion falsifier added.
- v23 to v24: field sites are clusters of at least 90 cells (124, 124b); fewest states justified by information cost (124c); relic stability reduced to a qubit count, threshold about 530 per site against about 127 estimated (124d, 124e); honest review in REVIEW.md; theorem classifier.
- v22 to v23: gravity via Jacobson, G from the cell area (123); A4 dropped as an input, the gauge group picked by fewest states within the searched family; second law and the cell area stated as the only premise and scale.
- v21 to v22: dark matter changed to primordial black holes (D3); D1, D2 superseded; gravity back to the standard entropic limit.
- v20 to v21: the graph measures its own dimension (122 to 122c); abelian search; 16-state bound extended to SU(2) × U(1)ᵏ.
- v19 to v20: colour from fewest states (121, 121b, search script); GUP relics ruled out, lattice gives β < 0 (N2c).
- v18 to v19: Λ within a factor of 3 (P2b); one-bit relics rejected (N2b); dark matter candidate from entropic gravity (D1, D2).
- v17 to v18: comb line width computed (N1b, N1c); the lines are resolvable at every mass. The step clock is placed inside the timeless state (120).
- v12 to v13: the first moment follows from clock capacity alone; P8 and P14 corrected from nats to bits; predictions split into reproduced results and four new ones; Bernoulli, atomic weights, Avogadro and Moore's limit added.
- v11 to v12: equipartition holds on every holographic screen, and the unit quaternions are proved isomorphic to SU(2).
- v10 to v11: sprinkling invariance proved for all count statistics, the cell-algebra symmetry group identified, and equipartition derived from the first law, so entropic gravity is no longer a separate hypothesis.
- v9 to v10: general continuum limit, frame-independent cell density, 12 force carriers, Hawking's temperature, and the Unruh entropy step.
- v8 to v9: cells are sprinkled at random, not on a grid. A grid breaks Lorentz symmetry (`regular_lattice_breaks_relativity`) and is ruled out by gamma-ray bursts.
- v7 to v8: time is emergent (Page and Wootters).
- v6 to v7: nine rules reduced to three axioms and one hypothesis.
- v5 to v6: rule 3 explains three generations; rule 8 no longer assumes a three-quark proton; rule 4 no longer assumes the electron's charge.
- v4 to v5: causality from dynamics; rules 7 to 9 added; weak tests replaced by derivations.
- v1 to v4: unit charge (2a), entanglement taken out of causation (4a), monogamy (7a), the transfer bound (24a), and conservation adopted from [1].

## References

[1] M. Smith, "Theory of Everything Proven in Lean 4: Smithian Fold Theory", Zenodo, 10.5281/zenodo.25120662 (v0.12, Dec 2026). Not peer reviewed; its data file says "a pass can preserve a mixed, null or adverse observation", so its pass counts are not used as evidence.

[2] PhysLean, github.com/HEPLean/PhysLean. Its module tree supplied topics for tests 29 to 37; the proofs here are independent.

[3a] T. Jacobson, "Thermodynamics of Spacetime: The Einstein Equation of State", Phys. Rev. Lett. 75 (1995) 1260, arXiv:gr-qc/9504004.
[3] E. Verlinde, "On the Origin of Gravity and the Laws of Newton", JHEP 04 (2011) 029, arXiv:1001.0785.

[4] J. D. Bekenstein and V. F. Mukhanov, "Spectroscopy of the quantum black hole", Phys. Lett. B 360 (1995) 7.

## Open research problems

Unsolved in the field, or needing a formalization effort far larger than this project.

| Problem | Where it stands here |
|---|---|
| Why three gauge factors | Fewest states, then smallest group, picks the SM within U(1) × SU(2) × SU(N) and SU(5) (121, 121b: colourless needs ≥ 16 states, SM 15). Bound extends to SU(2) × U(1)ᵏ; U(1)² search (charges ≤ 4, ≤ 8 states) finds none; no proof for all groups |
| Cartan classification in Lean | SU, SO, Sp facts proved (118 to 119c); completeness and exceptional algebras cited |
| 3+1D space from a random graph | The graph measures its dimension: related-pair fraction is 1/2 in 1+1D, proved for random orders (122); Myrheim-Meyer gives 1/10 in 4D (122c). Open: that the rules' graph has the 4D value |
| Different clocks agreeing | Causality relative to one clock proved (120) |
| Dark matter | Allowed, not predicted: primordial black holes of 10¹⁷ to 10²² g, no new fields, survive to today (D3); the cells' own fluctuations make none (D4), so their abundance needs an outside early-universe input. Entropic MOND-like gravity (D1, D2) superseded: it fails on clusters and the CMB, and no gravity change alone fixes the CMB. Relics rejected (N2b; N2c superseded) |
| Size of Λ | Within a factor of 3 (P2b) |
| Comb with all species and greybody | Photons derived by geometric optics, capture area 27πM² (N1f to N1h): rate over spacing below 0.3; with gravitons bounded the same way, below 0.6 (N1i). Page's numbers no longer needed |
