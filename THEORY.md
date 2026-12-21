# Theory ledger (TDD)

Each test is a Lean theorem. SUPERSEDED = an earlier theory version that Lean disproved (the counterexample is a proved theorem). Each one is fixed by the GREEN row after it and stays as a regression test.

Status: every test passes; nothing is failing. GREEN (weak) marks tests that check a near-trivial identity; see the skeptic review. `Model.v4_consistent` builds a universe where all v4 axioms hold at once, so the theory is consistent.
GREEN = proved and part of the current theory.

## The theory explained

**In one sentence:** the universe is a huge network of tiny quantum cells that only talk to their neighbors; space, the speed of light, and conservation laws come out of that, and entanglement is the glue that gives space its shape.

### What exists

There is no smooth space at the bottom. There are only **cells**, like pixels, each holding a small amount of quantum information (a qubit). Cells are joined by two kinds of connection:

- **Links** connect neighbors. Information and charge travel only along links.
- **Bridges** (Einstein–Rosen bridges) connect entangled cells. They are the ER = EPR idea: entanglement and tiny wormholes are the same thing.

### The six rules (axioms) and why each is there

| Rule | Plain meaning | Why we need it | What Lean derives from it |
|---|---|---|---|
| 1. Locality | Each tick, a cell reads only itself and its linked neighbors | Without it, anything could affect anything instantly | A maximum speed (light cone), tests 3 and 23 |
| 2. ER = EPR | Bridges belong to geometry, not to cause and effect | Lean showed bridges used as links allow faster-than-light messages (test 4a) | No signaling (4b); bridges only make space "shorter" (4c) |
| 3. Matter | One generation of quarks and leptons; gauge anomalies cancel | Anomalies make a quantum theory inconsistent | The charge pattern of real particles (1, 2b, 11) |
| 4. Observation | The electron has electric charge | Rule 3 alone allows a fake solution where only quarks are charged (test 2a) | Unique hypercharge ratios, so u = +2/3, d = −1/3, e = −1 |
| 5. Monogamy | A qubit cell can be bridged to at most one partner | Lean showed otherwise one qubit stores two bits (test 7a) | Entropy behaves like real entanglement entropy (5, 6, 7b) |
| 6. Flux | Charge moves along links, what leaves one cell arrives at the next, and no cell gives more than it has | Otherwise charge appears from nothing (13b) or goes negative (24a) | Conservation, Gauss and Kirchhoff laws, time reversal (13a, 14–24b) |

### How the familiar laws fit in

The rules above describe the deep level. The usual laws of physics are tested as the large-scale behavior that any working theory must reproduce:

- **Relativity** (tests 8, 25): a top speed exists by rule 1; the boost and E² − p² = m² are checked as the continuum description.
- **Newton, waves, oscillators, orbits** (9, 26, 27, 31–33, 36): the everyday limit.
- **Electricity** (10, 28): rule 6 is Kirchhoff's current law on the network.
- **Quantum and Nobel results** (38–53): photons, atoms, antimatter, Feynman's sum over paths, the Higgs, and Bell's test. Bell (52–53) is where nature picks quantum mechanics over local hidden variables, which fits rule 2: bridges correlate but never signal.

### Why we believe the rules don't contradict each other

`Model.v4_consistent` builds one complete toy universe (4 cells in a ring, 2 bridges, 1 unit of moving charge, 1 particle generation) and proves that every rule holds in it at once. If the rules contradicted each other, no such universe could exist.

### Skeptic review

An honest audit of what the proofs do and do not show.

- **Most physics tests are independent of the axioms.** Tests 8–11, 25–53 check laws the theory must reproduce, but they do not use rules 1–6. They show the laws are mathematically sound, not that the theory derives them.
- **Some tests are near-trivial identities**, marked GREEN (weak): for example series resistors, Planck's E = hν, Hubble homogeneity, vertex charge sums, and the electroweak ρ = 1, which assumes m_W = m_Z cos θ_W, its own conclusion.
- **No-signaling through bridges is true by construction.** Rule 2 keeps bridges out of the update rule, so `er_no_signaling` restates the light cone. The content is in test 4a, which shows the alternative fails.
- **Monogamy makes the qubit bound short.** Test 7b follows quickly once bridges are a matching; the real content is 7a.
- **The model is tiny.** `Model.v4_consistent` proves the rules can hold together, but in a 4-cell universe. Its bridges, charge and particle content are not coupled to each other.
- **Fixed in this review:** the light cone now has real dynamics behind it (3b, causality); the black-hole test no longer assumes no mass is radiated (51); the collision test derives the velocity swap instead of checking commutativity (27); the pendulum test states its small-angle assumption (33).

### What the theory does not explain yet

- **Gravity's dynamics.** Bridges shape distance, but we have not derived Einstein's equations.
- **Numbers of nature.** It predicts charge ratios, but not masses or the fine-structure constant.
- **The continuum limit.** The familiar laws are checked separately, not yet derived from the cells.

Lean guarantees the reasoning is correct. Only experiments can decide whether the rules describe our universe.

## Current theory (v4)

1. Substrate: cells on a graph; each tick a cell reads only itself and causal neighbors (`Local`).
2. ER = EPR: entangled pairs are joined by bridges that belong to the emergent geometry, not to causation.
3. Matter: one generation Q, u^c, d^c, L, e^c; gauge anomalies must cancel.
4. Observation: the electron is charged (e ≠ 0).
5. Entropy of a region = number of ER bridges crossing its boundary. Cells are qubits, so bridges are monogamous (each cell ends at most one bridge).
6. Charge moves only by antisymmetric flux along links, and no cell sends out more than it holds. Total charge is exactly conserved and never negative.

## Test log

| # | Claim | Result | File / theorem |
|---|---|---|---|
| 1 | One SM generation is anomaly free | GREEN | `Basic.sm_generation_anomaly_free` |
| 2a | Anomaly freedom alone fixes the hypercharges | SUPERSEDED by 2b: q=0, u=1, d=-1, l=0, e=0 | `Hypercharge.v1_fails` |
| 2b | Anomaly freedom + charged electron fixes all ratios (up to u ↔ d) | GREEN | `Hypercharge.v2_charges_unique` |
| 0 | 1 + 1 = 2 (ℕ by computation, ℝ by norm_num) | GREEN | `More.one_plus_one`, `one_plus_one_real` |
| 3 | Locality implies a light cone (max 1 hop per tick) | GREEN | `Emergent.light_cone` |
| 3b | Causality: under any local update rule, a cell's future depends only on starting values inside its light cone | GREEN | `Emergent.causality` |
| 4a | ER bridge as a causal link | SUPERSEDED by 4b: signals with no causal path | `Emergent.naiveER_signals` |
| 4b | ER bridge as geometry only: no signaling (true by construction once 4a is ruled out) | GREEN | `Emergent.er_no_signaling` |
| 4c | Bridges only shorten geometric distance | GREEN | `Emergent.causal_implies_geometric` |
| 5 | Pure state: S(A) = S(Aᶜ) | GREEN | `Entropy.S_compl` |
| 6 | Subadditivity: S(A ∪ B) ≤ S(A) + S(B); S(∅) = 0 | GREEN | `Entropy.S_subadditive`, `S_empty` |
| 7a | Any bridge graph respects the qubit bound S({c}) ≤ 1 | SUPERSEDED by 7b: cell 0 bridged to 1 and 2 gives S = 2 | `Entropy.v2_monogamy_fails` |
| 7b | Monogamous bridges ⇒ S({c}) ≤ 1 | GREEN | `Entropy.v3_qubit_bound` |
| 8 | Special relativity (8c weak): interval invariant, velocity addition stays below c, c invariant | GREEN | `Classical.interval_invariant`, `velocity_addition_subluminal`, `light_speed_invariant` |
| 9 | Newton: third law conserves momentum; constant force gives v = v₀ + at | GREEN (weak) | `Classical.momentum_conserved`, `constant_force` |
| 10 | Electricity: Coulomb forces equal and opposite; series and parallel resistors | GREEN (weak) | `Classical.coulomb_third_law`, `parallel_resistors`, `series_resistors` |
| 11 | Weak decay (11c weak): charges u = 2/3, d = −1/3, e = −1, ν = 0, W = −1 from derived hypercharges; beta decay conserves charge and lepton number; decay law and half-life | GREEN | `Classical.charges`, `beta_decay_charge`, `beta_decay_lepton`, `decay_law`, `half_life` |
| 12a | Preprint [1]: 1/α = 503846395469/3676744786 lies in the CODATA 2022 band | GREEN | `Zenodo.sft_alpha_in_band` |
| 12b | A 5-digit-denominator fraction 11320955/82613 also lies in the band, so a band match alone is not evidence | GREEN | `Zenodo.small_fraction_in_band` |
| 13a | Preprint [1] claim adopted: exact local conservation on the lattice (antisymmetric flux conserves total charge) | GREEN | `Zenodo.charge_conserved` |
| 13b | A non-antisymmetric flux conserves charge | SUPERSEDED by 13a: creates one unit from nothing | `Zenodo.nonantisymmetric_flux_fails` |
| 14 | No cell sends charge to itself | GREEN | `Flux.self_flux_zero` |
| 15 | Discrete divergence (Gauss) theorem: a region's gain = flux through its boundary | GREEN | `Flux.gauss_region` |
| 16 | Kirchhoff current law: total divergence is zero | GREEN | `Flux.netIn_sum_zero` |
| 17 | One tick conserves total charge | GREEN | `Flux.step_conserves` |
| 18 | Conservation over any number of ticks, flux may change each tick | GREEN | `Flux.run_conserves` |
| 19 | Zero flux changes nothing | GREEN (weak) | `Flux.zero_flux` |
| 20 | Superposition: physical fluxes add, inflows add | GREEN | `Flux.superposition` |
| 21 | Time reversal: the reversed flux undoes a tick | GREEN | `Flux.time_reversal` |
| 22 | A sealed region keeps its charge | GREEN | `Flux.sealed_region` |
| 23 | Locality: a cell with no links keeps its charge | GREEN | `Flux.isolated_cell` |
| 24a | Antisymmetry alone keeps charge ≥ 0 | SUPERSEDED by 24b: pulls 1 unit from an empty cell | `Flux.nonneg_fails` |
| 24b | Outflow ≤ charge held ⇒ charge stays ≥ 0 | GREEN | `Flux.nonneg_preserved` |
| 25 | Mass–energy: E² − p² = m² (rest: E = mc²) | GREEN | `More.energy_momentum` |
| 26 | Harmonic oscillator energy is constant | GREEN | `More.oscillator_energy` |
| 27 | Equal-mass elastic collision: conservation of momentum and energy forces pass-through or velocity swap | GREEN | `More.equal_mass_collision` |
| 28 | Kirchhoff voltage law for one loop | GREEN | `More.kirchhoff_voltage` |
| 29–30 | Optics: crossed polarizers block light; Malus intensity ≤ input | GREEN | `Topics.malus_crossed`, `malus_bound` |
| 31 | Orbits: Kepler's third law for a circular orbit | GREEN | `Topics.kepler_third` |
| 32 | Damped oscillator: damping never speeds a body up | GREEN | `Topics.damping_slows` |
| 33 | Pendulum (small-angle, sin θ ≈ θ): θ = A cos(√(g/L) t) solves m L θ'' = −m g θ for every mass, and repeats after 2π√(L/g); mass drops out of the derivation | GREEN | `Topics.pendulum_solves`, `pendulum_period` |
| 34 | Tight-binding chain: band energy lies in [−2t, 2t] | GREEN | `Topics.band_width` |
| 35 | FLRW cosmology: Hubble's law looks the same from every galaxy | GREEN (weak) | `Topics.hubble_homogeneous` |
| 36 | Wave equation (d'Alembert): for any twice-differentiable f, u = f(x − t) satisfies u_tt = u_xx | GREEN | `Topics.wave_dalembert` |
| 37 | Probability: splitting a probability conserves it | GREEN (weak) | `Topics.probability_split` |
| 38 | Nobel 1918, Planck: E = hν | GREEN (weak) | `Nobel.planck` |
| 39 | Nobel 1921, Einstein: no photoelectrons below threshold | GREEN (weak) | `Nobel.photoelectric_threshold` |
| 40 | Nobel 1922, Bohr: downward transitions emit positive energy | GREEN | `Nobel.bohr_emission` |
| 41 | Nobel 1927, Compton: shift in [0, 2k] | GREEN | `Nobel.compton_shift` |
| 42 | Nobel 1929, de Broglie: λ = h/p | GREEN (weak) | `Nobel.de_broglie` |
| 43 | Nobel 1933, Dirac: negative-energy root (antimatter) | GREEN (weak) | `Nobel.dirac_negative_energy` |
| 44–46 | Nobel 1965, Feynman et al. (QED): sum over paths with interference, dark fringe, charge conserved at vertices | GREEN | `Nobel.feynman_two_paths`, `feynman_dark_fringe`, `feynman_vertex_charge` |
| 47 | Nobel 1979, Glashow–Salam–Weinberg: ρ = 1 | GREEN (weak) | `Nobel.electroweak_rho` |
| 48 | Nobel 2004, Gross–Politzer–Wilczek: asymptotic freedom with 6 quarks, lost at 17 | GREEN | `Nobel.asymptotic_freedom` |
| 49 | Nobel 2013, Englert–Higgs: Higgs vacuum is a flat point of the potential | GREEN | `Nobel.higgs_vacuum` |
| 50 | Nobel 2015, Kajita–McDonald: oscillation probability in [0, 1] | GREEN | `Nobel.neutrino_oscillation` |
| 51 | Nobel 2017, LIGO + Hawking area theorem: two equal black holes can radiate at most (2 − √2)M ≈ 29% | GREEN | `Nobel.hawking_radiation_bound` |
| 52–53 | Nobel 2022, Aspect–Clauser–Zeilinger: local models obey CHSH ≤ 2; quantum reaches 2√2 | GREEN | `Nobel.chsh_local`, `chsh_quantum_violates` |
| M | **Consistency: one concrete universe satisfies every v4 axiom** (4-cell ring, 2 bridges, 1 unit of flowing charge, 1 SM generation) | GREEN | `Model.v4_consistent` |

## Revisions

- v1 → v2 (matter): added the observation e ≠ 0. Anomaly conditions alone allow a family of solutions where only the quarks carry hypercharge.
- v1 → v2 (ER = EPR): bridges moved from `dependsOn` to a separate `bridge` relation. This matches ER = EPR: wormholes are non-traversable.

- v2 → v3 (entropy): bridges must be monogamous. An arbitrary bridge graph lets one qubit hold two bits of entanglement.

- v3 (charge): adopted exact local conservation from [1] as an axiom on flux.
- v3 → v4 (charge): added the outflow bound. Antisymmetry alone allows negative charge.

## Open tests (next)

- Strong subadditivity: S(A ∪ B) + S(A ∩ B) ≤ S(A) + S(B).
- Area law: under monogamy, S(A) ≤ |A|.
- Dynamics: local unitary steps change S(A) by at most the boundary size per tick.
- Predict 1/α from the theory with fewer free choices than digits matched (our theory does not predict α yet).

## Scope

Lean proves these laws follow from the stated axioms. It does not prove the axioms describe nature; that is the job of experiment.

## References

[2] PhysLean, github.com/HEPLean/PhysLean. Its module tree supplied the topics for tests 29–37; the proofs here are independent.


[1] M. Smith, "Theory of Everything Proven in Lean 4 — Smithian Fold Theory", Zenodo, 10.5281/zenodo.25120662 (v0.12, Dec 2026). Not peer reviewed. Its data file states that "a pass can preserve a mixed, null or adverse observation", so its pass counts are not used as evidence here.
