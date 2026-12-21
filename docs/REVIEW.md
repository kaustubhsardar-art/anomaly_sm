# Honest review (v24)

A self-review of where the project stands. Written to be read by a skeptic.

## What Lean does and does not check

Lean checks that each conclusion follows from its stated hypotheses. It does not check that the hypotheses are true physics. Of 264 theorems in EmergentPhysics, 59 are one-tactic checks (arithmetic, `decide`, `norm_num`); the rest have longer proofs, though some of those are still algebra once the physics is put in as a hypothesis. Run `scripts/classify_theorems.py` for the current split.

## Main weaknesses

1. **The rules are three ideas joined, not one mechanism.** Rule 1 is close to causal set theory, rule 2 to holographic and entanglement bounds, rule 3 to anomaly-free model building. Nothing yet builds the Standard Model as dynamics on the cell graph. The theory says which gauge theory is consistent and cheapest; it does not show the cells produce it.
2. **One qubit per cell clashed with fields at a point.** Three generations need 90 fermionic modes per point. v24 fixes this by making a field site a cluster of at least 90 cells (test 124), which also makes the field lattice at least 4.48 cell lengths across.
3. **Fewest states looked chosen after the fact.** It was picked knowing the answer. v24 gives it a reason: under rule 2 every state costs cells, so fewest states is cheapest information (124c). It is still checked only within U(1) × SU(2) × SU(N) and SU(5).
4. **Several key steps are cited.** Jacobson's derivation of Einstein's equations, the Unruh temperature, Page's greybody data, Cartan's classification, Weinberg's operator, Sorkin's √V argument.
5. **Some results have free order-one factors.** Λ ~ 1/√V is right to a factor of 3, but the coefficient is not fixed. Primordial black hole abundance is not predicted.
6. **Predictions mostly concern scales no experiment reaches soon.** The comb (N1) needs ringdown precision far beyond current detectors; the lightest black hole (N2) is Planck scale. Neutrinoless double-beta decay is the nearest test, and it is shared with many theories.

## What changed in v24

- Field sites are cell clusters (124, 124b), resolving weakness 2.
- Fewest states justified by information cost (124c).
- (Superseded in v25: the next item used a regular-lattice momentum cutoff, which has a preferred frame and contradicts rule 1. Relics stay ruled out by N2b.) The relic question is now a count (124d, 124e): relics are stable only if a site holds more than about 530 qubits. Fermions give 90. A rough quantum-link count adds about 33 for the gauge fields (one link per direction, about 1, 4 and 6 qubits for U(1), SU(2) and SU(3) rishons) and about 4 for the Higgs, near 127 in total, well short of 530. So N2b stands, with the caveat that the link truncation is a choice.
- A theorem classifier separates one-tactic checks from longer proofs.

## What a referee would ask next

- Build one gauge field as a quantum link model on the cell graph and show it has the right continuum limit.
- Prove that the rules' random graph has Myrheim-Meyer dimension 4, not just that the estimator works in 2D.
- Search gauge groups outside the current family, or prove the 15-state minimum in general.

## v25

- A gauge field built on the cells: the U(1) quantum link model, with Gauss's law preserved (125), flux kept in one qubit (125b) and charge conserved (125c). First dynamics on the cells, in one dimension and for U(1) only.
- N2c and 124d, 124e superseded: they used a frame-dependent momentum cutoff, which rule 1 forbids.
- Nearest new test: random sprinkling has no preferred frame, so the speed of light must not depend on photon energy at any order. Gamma-ray timing (LHAASO, CTA, Fermi) tests this now; current bounds put any linear effect above the Planck energy, consistent so far. Any detection rules the theory out. Causal set theory makes the same prediction.

## v26

- The U(1) gauge field now runs on any finite cell graph, so on the random graph of rule 1 itself (126, 126b).
- Not fixed, and why: SU(2) and SU(3) links need rishon constructions; the continuum limit needs analysis this project does not have; proving Jacobson, Unruh, Page or Cartan in Lean is beyond a single project. These stay listed as open.

## v27

- Weakness 1: SU(2) and SU(3) gauge invariance on cell links, for hopping (127) and Wilson loops (127b), any unitary group. Still missing: the finite-dimensional (rishon) form of non-abelian links and the continuum limit.
- Weakness 4: the algebraic core of Jacobson's derivation is proved in 3+1D (123b): a symmetric tensor that vanishes on every null vector is a multiple of the metric. Still cited: the Unruh temperature, the Raychaudhuri step, Page's greybody numbers, Cartan's classification. Each needs analysis (Fourier transforms on accelerated paths, wave scattering, Lie theory) on a scale this project cannot reach yet.

## v28

- Non-abelian links made finite with rishons (128, 128b): about 4.3 qubits per SU(3) link and 2.6 per SU(2) link, consistent with the site estimate above.
- The Raychaudhuri step of Jacobson's argument is integrated (123c); only the linearized Raychaudhuri equation and the Unruh temperature stay cited.
- Primordial black hole abundance: the cells' own fluctuations make none (D4). D3 now needs an outside input. This weakens the dark matter account; it does not rescue it.
- Still open: a proof over every gauge group (the 15-state minimum in general), and masses and couplings beyond the few derived. Neither has a route in sight here.

## v29

- The Unruh temperature is now proved from the Bogoliubov relations (123d): the occupation is exactly 1/(eˣ − 1). Only the ratio β/α = e^(−2πΩc/a), from analytic continuation, stays cited.
- Electroweak masses: the photon stays massless, m_Z² = (g² + g'²)v²/4 and m_W²/m_Z² = cos²θ_W (129 to 129c). The couplings themselves are inputs.
- Still cited after v29: the linearized Raychaudhuri equation, the Bogoliubov ratio, Page's greybody numbers, Cartan's classification, Weinberg's operator, Sorkin's coefficient.

## v30

- Closed: the Bogoliubov ratio, now proved from the horizon continuation (123e, 123f), so the Unruh temperature needs no cited step beyond the mode form λ^(iw).
- Closed: Weinberg's operator, now shown the unique dimension-5 term by checking all fermion pairs (130c), for hypercharge and colour; SU(2) and Lorentz structure not checked.
- Still cited: the linearized Raychaudhuri equation (needs Lorentzian geometry, absent from Mathlib), Page's greybody numbers (numerical scattering), Cartan's classification (a Mathlib-scale project), Sorkin's order-one coefficient (not fixed by any argument known).

## v31

- Closed: the linearized Raychaudhuri equation, derived from geodesic deviation by matrix algebra (123g, 123h), plus the full form with shear and rotation (123i). Curvature enters only through the deviation equation ξ'' = −Rξ, which is how curvature is measured. Gravity's chain from the cells to Einstein's equations now has no cited step except that definition and the mode form λ^(iw).

## v32

- Closed: the Unruh mode form, from the accelerated observer's path (123j, 123k). The Unruh temperature now has no cited step.

What remains cited or open, and why it stays that way here:

| Item | Why it cannot be closed in this project |
|---|---|
| Page's greybody numbers (N1d) | Closed in v35 for the comb: photons by geometric optics (N1f to N1h) and gravitons bounded the same way (N1i). Page's exact values are still quoted for comparison |
| Cartan's classification | Thousands of lines of Lie theory; a community Mathlib project |
| Sorkin's order-one coefficient for Λ | No known argument fixes it, in this theory or in causal set theory |
| A 15-state minimum over every gauge group | Needs the classification plus all representations; open research |
| Masses and couplings | No mechanism in the rules fixes them; open in every approach |
| How primordial black holes formed (D4) | The rules give no early-universe spectrum |
| Continuum limit of the cell gauge fields | Needs renormalization theory; open in lattice gauge theory too |

## v36

- A real failure found: with SU(2) triplets allowed, a colourless theory with 9 states (two singlets, two doublets, one triplet) is anomaly free, chiral and massive through one Higgs (121c, 121d). Fewest states alone would choose it over the Standard Model. The principle now asks first for the smallest representation per field. That is an added assumption, and it should be judged as one.
