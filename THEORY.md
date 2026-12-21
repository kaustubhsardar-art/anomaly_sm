# Theory ledger (TDD)

Each test is a Lean theorem. RED = an earlier theory version that Lean disproved (counterexample proved). Each RED row is fixed by the GREEN row after it and is kept as a regression test.
GREEN = proved. A RED result forces a theory revision.

## Current theory (v3)

1. Substrate: cells on a graph; each tick a cell reads only itself and causal neighbors (`Local`).
2. ER = EPR: entangled pairs are joined by bridges that belong to the emergent geometry, not to causation.
3. Matter: one generation Q, u^c, d^c, L, e^c; gauge anomalies must cancel.
4. Observation: the electron is charged (e ≠ 0).
5. Entropy of a region = number of ER bridges crossing its boundary. Cells are qubits, so bridges are monogamous (each cell ends at most one bridge).

## Test log

| # | Claim | Result | File / theorem |
|---|---|---|---|
| 1 | One SM generation is anomaly free | GREEN | `Basic.sm_generation_anomaly_free` |
| 2a | Anomaly freedom alone fixes the hypercharges | RED (v1), fixed by 2b: q=0, u=1, d=-1, l=0, e=0 | `Hypercharge.v1_fails` |
| 2b | Anomaly freedom + charged electron fixes all ratios (up to u ↔ d) | GREEN | `Hypercharge.v2_charges_unique` |
| 3 | Locality implies a light cone (max 1 hop per tick) | GREEN | `Emergent.light_cone` |
| 4a | ER bridge as a causal link | RED (v1), fixed by 4b: signals with no causal path | `Emergent.naiveER_signals` |
| 4b | ER bridge as geometry only: no signaling | GREEN | `Emergent.er_no_signaling` |
| 4c | Bridges only shorten geometric distance | GREEN | `Emergent.causal_implies_geometric` |
| 5 | Pure state: S(A) = S(Aᶜ) | GREEN | `Entropy.S_compl` |
| 6 | Subadditivity: S(A ∪ B) ≤ S(A) + S(B); S(∅) = 0 | GREEN | `Entropy.S_subadditive`, `S_empty` |
| 7a | Any bridge graph respects the qubit bound S({c}) ≤ 1 | RED (v2), fixed by 7b: cell 0 bridged to 1 and 2 gives S = 2 | `Entropy.v2_monogamy_fails` |
| 7b | Monogamous bridges ⇒ S({c}) ≤ 1 | GREEN | `Entropy.v3_qubit_bound` |
| 8 | Special relativity: interval invariant, velocity addition stays below c, c invariant | GREEN | `Classical.interval_invariant`, `velocity_addition_subluminal`, `light_speed_invariant` |
| 9 | Newton: third law conserves momentum; constant force gives v = v₀ + at | GREEN | `Classical.momentum_conserved`, `constant_force` |
| 10 | Electricity: Coulomb forces equal and opposite; series and parallel resistors | GREEN | `Classical.coulomb_third_law`, `parallel_resistors`, `series_resistors` |
| 11 | Weak decay: charges u = 2/3, d = −1/3, e = −1, ν = 0, W = −1 from derived hypercharges; beta decay conserves charge and lepton number; decay law and half-life | GREEN | `Classical.charges`, `beta_decay_charge`, `beta_decay_lepton`, `decay_law`, `half_life` |

## Revisions

- v1 → v2 (matter): added the observation e ≠ 0. Anomaly conditions alone allow a family of solutions where only the quarks carry hypercharge.
- v1 → v2 (ER = EPR): bridges moved from `dependsOn` to a separate `bridge` relation. This matches ER = EPR: wormholes are non-traversable.

- v2 → v3 (entropy): bridges must be monogamous. An arbitrary bridge graph lets one qubit hold two bits of entanglement.

## Open tests (next)

- Strong subadditivity: S(A ∪ B) + S(A ∩ B) ≤ S(A) + S(B).
- Area law: under monogamy, S(A) ≤ |A|.
- Dynamics: local unitary steps change S(A) by at most the boundary size per tick.

## Scope

Lean proves these laws follow from the stated axioms. It does not prove the axioms describe nature; that is the job of experiment.
