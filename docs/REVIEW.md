# Honest review (v37)

A self-review of where the project stands, written to be read by a skeptic. The current state comes first; the history of each version is at the end.

## What Lean does and does not check

Lean checks that each conclusion follows from its stated hypotheses. It does not check that the hypotheses are true physics. `scripts/classify_theorems.py` finds 304 theorem and lemma declarations in EmergentPhysics, of which 72 are one-tactic checks (arithmetic, `decide`, `norm_num` and similar) and 232 have longer proofs. Some longer proofs are still algebra once the physics is put in as a hypothesis. The README count (307, from `scripts/count_theorems.sh`) uses a slightly different pattern; CI keeps that one in sync.

## Main weaknesses now

1. **The gauge group needs an added assumption.** Fewest states alone fails: a colourless theory with 9 states (two singlets, two doublets, one SU(2) triplet) is anomaly free, chiral and massive through one Higgs (121c, 121d), so fewest states picks it over the Standard Model's 15. The repair, asking first for the smallest representation per field, is an assumption and should be judged as one. Two candidate principles that might replace it were tested and fail: asymptotic freedom (both theories pass) and information cost (the 9-state theory is cheaper). v37 tried a third: making more matter than antimatter needs CP violation, and one copy has none (121g). But two copies have two CP phases and only 18 states, fewer than the Standard Model's 45 (121i), so this fails too. Requiring an unbroken non-abelian force works: with colour required, `scripts/coloured_search.py` finds no theory below 15 states, and at 15 only the Standard Model (up to sign and conjugation), over SU(3) reps 1, 3, 3̄, SU(2) reps 1, 2, 3 and every field coupled to one Higgs. It is also an assumption, but it is a physical one (a confining force, needed for nuclei) and it replaces the smallest-representation step instead of adding to it.
2. **The search is not over every gauge group.** The 15-state minimum is checked within U(1) × SU(2) × SU(N), SU(5) and the colourless searches in `scripts/`. A general proof needs Cartan's classification and all representations.
3. **The rules are three ideas joined, not one mechanism.** Gauge fields now live on the cell graph (125 to 128), but nothing shows the cells produce the Standard Model's dynamics in the continuum. The continuum limit is open, as it is in lattice gauge theory.
4. **Some results keep free order-one factors.** Λ ~ 1/√V is right to within a factor of 3, and the coefficient depends on convention (about 0.36 or 9.1 against about 2.1 measured). No argument fixes it.
5. **Dark matter is weak.** Verlinde-style emergent gravity failed on clusters and the CMB and was dropped. Primordial black holes survive (D3), but the cells make none (D4), so their origin is an outside input.
6. **Masses and couplings are inputs.** The electroweak relations (129 to 129c) are derived; the couplings are not. A crude Higgs mass estimate gives about 420 GeV, which is wrong, so it is not claimed.
7. **Predictions mostly concern scales no experiment reaches soon.** The nearest tests are no energy-dependent light speed (gamma-ray timing, shared with causal set theory) and neutrinoless double-beta decay (Majorana neutrinos, shared with many theories). The comb (N1) needs ringdown or absorption precision far beyond current detectors.

## Still cited, and why

| Item | Why it stays cited here |
|---|---|
| Cartan's classification | Thousands of lines of Lie theory; a community Mathlib project. The rank 1 and 2 facts used are proved (118 to 119c) |
| Page's greybody numbers | Quoted for comparison only; the comb result no longer needs them (N1f to N1i) |
| Sorkin's order-one coefficient for Λ | No known argument fixes it, in this theory or in causal set theory |
| Origin of primordial black holes | The rules give no early-universe spectrum |

Gravity's chain from the cells to Einstein's equations (Jacobson, Unruh, Raychaudhuri, Bogoliubov) has no cited step left; see the v27 to v32 notes below.

## What a referee would ask next

- A principle that excludes the 9-state theory without being chosen to do so.
- A proof of the minimum over every gauge group, or a counterexample with fewer than 9 states under the current assumptions.
- The continuum limit of the cell gauge fields, and Myrheim-Meyer dimension 4 for the rules' random graph (only the estimator is proved, 122 to 122c).

## History

### v24

- Field sites are clusters of at least 90 cells (124, 124b), so one qubit per cell no longer clashes with 90 fermionic modes per point.
- Fewest states justified by information cost (124c). v36 later showed this does not single out the Standard Model.
- Relic count (124d, 124e), superseded in v25.
- A theorem classifier separates one-tactic checks from longer proofs.

### v25

- U(1) quantum link model on the cells: Gauss's law preserved (125), flux in one qubit (125b), charge conserved (125c).
- N2c, 124d and 124e superseded: they used a frame-dependent momentum cutoff, which rule 1 forbids.
- New test: no preferred frame, so the speed of light must not depend on photon energy. Current gamma-ray bounds are consistent; any detection rules the theory out.

### v26

- The U(1) gauge field runs on any finite cell graph (126, 126b).

### v27

- SU(2) and SU(3) gauge invariance on cell links for hopping (127) and Wilson loops (127b).
- Jacobson's algebraic core in 3+1D (123b): a symmetric tensor vanishing on every null vector is a multiple of the metric.

### v28

- Non-abelian links made finite with rishons (128, 128b): about 4.3 qubits per SU(3) link and 2.6 per SU(2) link.
- The Raychaudhuri step integrated (123c).
- The cells' own fluctuations make no primordial black holes (D4).

### v29

- Unruh occupation 1/(eˣ − 1) from the Bogoliubov relations (123d).
- Electroweak masses: massless photon, m_Z² = (g² + g'²)v²/4, m_W²/m_Z² = cos²θ_W (129 to 129c).

### v30

- Bogoliubov ratio from the horizon continuation (123e, 123f).
- Weinberg's operator is the unique dimension-5 term for hypercharge and colour (130c); SU(2) and Lorentz structure not checked.

### v31

- Linearized Raychaudhuri equation from geodesic deviation (123g, 123h), and the full form with shear and rotation (123i).

### v32

- Unruh mode form from the accelerated observer's path (123j, 123k). The Unruh temperature has no cited step.

### v33

- N1 clarified as absorption lines, not quasinormal tones. This theory's area step, Hod's and Maggiore's shown distinct (N1e).

### v34

- Photon greybody from the photon sphere (N1f to N1h), within a few percent of Page.

### v35

- Comb resolvability shown without Page's numbers (N1i). CI checks for `sorry` and a stale theorem count.

### v36

- Fewest states fails against the 9-state triplet theory (121c, 121d); repaired by the smallest-representation assumption. See weakness 1.

### v37

- The 9-state rival checked with real couplings: four Yukawas conserve hypercharge (121e) and every charged state is massive (121f), so the counterexample is genuine, not an artifact of the search.
- Matter over antimatter tested as the excluding principle: one copy has no CP phase (121g) and an anomalous global charge (121h), but two copies have phases with 18 states (121i). It does not exclude the rival.
- An unbroken non-abelian force as the alternative assumption: with it, the Standard Model is the unique 15-state minimum in the searched space, triplets allowed (`scripts/coloured_search.py`).
