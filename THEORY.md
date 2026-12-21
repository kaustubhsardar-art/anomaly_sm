# Theory ledger (TDD)

Each test is a Lean theorem. SUPERSEDED = an earlier theory version that Lean disproved (the counterexample is a proved theorem). Each one is fixed by the GREEN row after it and stays as a regression test.

Status: every test passes; nothing is failing. `Model.v4_consistent` builds a universe where all v4 axioms hold at once, so the theory is consistent.
GREEN = proved and part of the current theory.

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
| 3 | Locality implies a light cone (max 1 hop per tick) | GREEN | `Emergent.light_cone` |
| 4a | ER bridge as a causal link | SUPERSEDED by 4b: signals with no causal path | `Emergent.naiveER_signals` |
| 4b | ER bridge as geometry only: no signaling | GREEN | `Emergent.er_no_signaling` |
| 4c | Bridges only shorten geometric distance | GREEN | `Emergent.causal_implies_geometric` |
| 5 | Pure state: S(A) = S(Aᶜ) | GREEN | `Entropy.S_compl` |
| 6 | Subadditivity: S(A ∪ B) ≤ S(A) + S(B); S(∅) = 0 | GREEN | `Entropy.S_subadditive`, `S_empty` |
| 7a | Any bridge graph respects the qubit bound S({c}) ≤ 1 | SUPERSEDED by 7b: cell 0 bridged to 1 and 2 gives S = 2 | `Entropy.v2_monogamy_fails` |
| 7b | Monogamous bridges ⇒ S({c}) ≤ 1 | GREEN | `Entropy.v3_qubit_bound` |
| 8 | Special relativity: interval invariant, velocity addition stays below c, c invariant | GREEN | `Classical.interval_invariant`, `velocity_addition_subluminal`, `light_speed_invariant` |
| 9 | Newton: third law conserves momentum; constant force gives v = v₀ + at | GREEN | `Classical.momentum_conserved`, `constant_force` |
| 10 | Electricity: Coulomb forces equal and opposite; series and parallel resistors | GREEN | `Classical.coulomb_third_law`, `parallel_resistors`, `series_resistors` |
| 11 | Weak decay: charges u = 2/3, d = −1/3, e = −1, ν = 0, W = −1 from derived hypercharges; beta decay conserves charge and lepton number; decay law and half-life | GREEN | `Classical.charges`, `beta_decay_charge`, `beta_decay_lepton`, `decay_law`, `half_life` |
| 12a | Preprint [1]: 1/α = 503846395469/3676744786 lies in the CODATA 2022 band | GREEN | `Zenodo.sft_alpha_in_band` |
| 12b | A 5-digit-denominator fraction 11320955/82613 also lies in the band, so a band match alone is not evidence | GREEN | `Zenodo.small_fraction_in_band` |
| 13a | Preprint [1] claim adopted: exact local conservation on the lattice (antisymmetric flux conserves total charge) | GREEN | `Zenodo.charge_conserved` |
| 13b | A non-antisymmetric flux conserves charge | SUPERSEDED by 13a: creates one unit from nothing | `Zenodo.nonantisymmetric_flux_fails` |
| 14 | No cell sends charge to itself | GREEN | `Flux.self_flux_zero` |
| 15 | Discrete divergence (Gauss) theorem: a region's gain = flux through its boundary | GREEN | `Flux.gauss_region` |
| 16 | Kirchhoff current law: total divergence is zero | GREEN | `Flux.netIn_sum_zero` |
| 17 | One tick conserves total charge | GREEN | `Flux.step_conserves` |
| 18 | Conservation over any number of ticks, flux may change each tick | GREEN | `Flux.run_conserves` |
| 19 | Zero flux changes nothing | GREEN | `Flux.zero_flux` |
| 20 | Superposition: physical fluxes add, inflows add | GREEN | `Flux.superposition` |
| 21 | Time reversal: the reversed flux undoes a tick | GREEN | `Flux.time_reversal` |
| 22 | A sealed region keeps its charge | GREEN | `Flux.sealed_region` |
| 23 | Locality: a cell with no links keeps its charge | GREEN | `Flux.isolated_cell` |
| 24a | Antisymmetry alone keeps charge ≥ 0 | SUPERSEDED by 24b: pulls 1 unit from an empty cell | `Flux.nonneg_fails` |
| 24b | Outflow ≤ charge held ⇒ charge stays ≥ 0 | GREEN | `Flux.nonneg_preserved` |
| 25 | Mass–energy: E² − p² = m² (rest: E = mc²) | GREEN | `More.energy_momentum` |
| 26 | Harmonic oscillator energy is constant | GREEN | `More.oscillator_energy` |
| 27 | Equal-mass elastic collision conserves momentum and energy | GREEN | `More.equal_mass_collision` |
| 28 | Kirchhoff voltage law for one loop | GREEN | `More.kirchhoff_voltage` |
| 29–30 | Optics: crossed polarizers block light; Malus intensity ≤ input | GREEN | `Topics.malus_crossed`, `malus_bound` |
| 31 | Orbits: Kepler's third law for a circular orbit | GREEN | `Topics.kepler_third` |
| 32 | Damped oscillator: damping never speeds a body up | GREEN | `Topics.damping_slows` |
| 33 | Pendulum: small-angle period has no mass term (true by construction) | GREEN | `Topics.pendulum_mass_free` |
| 34 | Tight-binding chain: band energy lies in [−2t, 2t] | GREEN | `Topics.band_width` |
| 35 | FLRW cosmology: Hubble's law looks the same from every galaxy | GREEN | `Topics.hubble_homogeneous` |
| 36 | Wave equation: a linear profile f(x − t) moves at speed 1 | GREEN | `Topics.wave_travels` |
| 37 | Probability: splitting a probability conserves it | GREEN | `Topics.probability_split` |
| 38 | Nobel 1918, Planck: E = hν | GREEN | `Nobel.planck` |
| 39 | Nobel 1921, Einstein: no photoelectrons below threshold | GREEN | `Nobel.photoelectric_threshold` |
| 40 | Nobel 1922, Bohr: downward transitions emit positive energy | GREEN | `Nobel.bohr_emission` |
| 41 | Nobel 1927, Compton: shift in [0, 2k] | GREEN | `Nobel.compton_shift` |
| 42 | Nobel 1929, de Broglie: λ = h/p | GREEN | `Nobel.de_broglie` |
| 43 | Nobel 1933, Dirac: negative-energy root (antimatter) | GREEN | `Nobel.dirac_negative_energy` |
| 44–46 | Nobel 1965, Feynman et al. (QED): sum over paths with interference, dark fringe, charge conserved at vertices | GREEN | `Nobel.feynman_two_paths`, `feynman_dark_fringe`, `feynman_vertex_charge` |
| 47 | Nobel 1979, Glashow–Salam–Weinberg: ρ = 1 | GREEN | `Nobel.electroweak_rho` |
| 48 | Nobel 2004, Gross–Politzer–Wilczek: asymptotic freedom with 6 quarks, lost at 17 | GREEN | `Nobel.asymptotic_freedom` |
| 49 | Nobel 2013, Englert–Higgs: Higgs vacuum is a flat point of the potential | GREEN | `Nobel.higgs_vacuum` |
| 50 | Nobel 2015, Kajita–McDonald: oscillation probability in [0, 1] | GREEN | `Nobel.neutrino_oscillation` |
| 51 | Nobel 2017, LIGO: merging black holes do not lose horizon area | GREEN | `Nobel.black_hole_area` |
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
