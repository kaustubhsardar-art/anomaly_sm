# Lean 4 Physics: a test-driven theory of everything

A candidate "theory of everything" built test-first and machine-checked in **Lean 4 + Mathlib**.

The theory: the universe is a network of tiny quantum cells that only talk to their neighbors. Space, time and the speed of light come out of that network; entanglement (ER = EPR bridges) shapes space; gravity is the statistics of the information the bridges carry.

Every physical claim is a Lean theorem. When a claim fails, Lean proves the counterexample, the theory is revised, and the failed version stays as a regression test.

- **142 theorems, 0 `sorry`, 0 warnings.** Only Lean's standard axioms are used.
- **3 axioms + 1 hypothesis.** Locality, finite capacity, and consistency with minimality; the other rules are derived from them in Lean.
- **One concrete universe** satisfies the core rules at once, so they are consistent.

## Read next

| File | What it is |
|---|---|
| [THEORY.md](THEORY.md) | The three axioms, the nine rules derived from them, a coverage map of all physics areas (derived, mechanism or open), the full test log and the skeptic review |
| [FOR_KIDS.md](FOR_KIDS.md) | The same ideas explained for a curious child |

## What is covered

- **Emergent spacetime:** light cone, causality, the speed limit is reached
- **ER = EPR:** bridges shape space but cannot carry signals; Bell tests (local ≤ 2, quantum 2√2)
- **Standard Model:** anomaly cancellation, hypercharges and electric charges derived from Higgs masses and a neutral vacuum (no charge put in by hand), 3 colors and 3 generations as the smallest consistent choices, minimal particle content, sterile right-handed neutrino
- **Entanglement entropy:** complement symmetry, subadditivity, strong subadditivity, area law
- **Conservation:** Gauss and Kirchhoff laws, time reversal, Newton's third law, QED charge conservation for all diagrams
- **Gravity:** Newton's law from entropic gravity, why gravity is weak, black holes, Hawking's area bound
- **Classical and Nobel physics:** relativity, waves, orbits, Planck, Bohr, Dirac, Feynman, Higgs, asymptotic freedom, neutrino oscillation, Big Bang age

## Build

Requires [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Layout

| Module | Contents |
|---|---|
| `Basic`, `Hypercharge`, `Higgs`, `Colors` | Anomaly cancellation and hypercharge uniqueness |
| `Substrate`, `Coupling` | Cells, locality, causality, ER bridges, no-signaling |
| `Entropy` | Bridge-count entropy and monogamy |
| `Flux` | Charge transport on the lattice |
| `Classical`, `More`, `Topics`, `Nobel`, `Strong` | Laws the theory must reproduce |
| `Axioms`, `Fixes`, `Explain` | Theory fixes and rules 7–9 |
| `Model`, `Zenodo` | A concrete consistent universe; tests of an external preprint's claims |

## Limits

Lean proves that results follow from the rules. It cannot prove the rules describe nature; that is for experiment. Particle masses, the fine-structure constant, dark matter and Einstein's full field equations are still open (see the coverage map).
