# A theory of everything in Lean 4, written test-first

[![Lean Action CI](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-4-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-yes-purple)
![Theorems](https://img.shields.io/badge/theorems-222-brightgreen)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)

This repo is an experiment: start from three short rules about a universe made of qubits, and see how much known physics can be derived from them, with every step checked by the [Lean 4](https://lean-lang.org) proof assistant. When a version of the theory failed a test, it was changed, and the failing version was kept as a regression test.

It has 222 theorems, no `sorry`, and only Lean's standard axioms.

## The three rules

1. **Locality.** Space is made of cells scattered at random, and a cell is only affected by its neighbors. The universe as a whole is in one timeless state.
2. **Finite capacity.** Each cell is one qubit, so it can share at most one bit of entanglement.
3. **Consistency.** The quantum field theory on the cells has no gauge anomalies, one Higgs field and a neutral vacuum, and uses the smallest particle content that satisfies these.

```mermaid
flowchart LR
  A1["1. Locality"] --> T["time, space, causality"]
  A1 --> F["conservation laws"]
  A2["2. Finite capacity"] --> E["entanglement limits"]
  A2 --> G["gravity, black holes"]
  A3["3. Consistency"] --> P["particle charges,<br/>3 colors, 3 generations"]
```

## What is derived, and how strongly

The results are not all equally strong, and it matters which is which.

- **Derived from the rules alone.** Particle charges (+2/3, −1/3, −1, 0) follow from anomaly cancellation plus the Higgs couplings. Three colors and three generations are the smallest numbers that pass the consistency and CP-violation tests. Wormhole-style entanglement (ER = EPR) cannot carry messages. A cell can't be fully entangled with two others. Charge is conserved on any network of cells. A finite clock forces a first moment.
- **Derived with standard physics added.** Newton's law, Hawking's black-hole temperature and the Friedmann equation use the qubit rule together with ordinary thermodynamics and quantum field theory results, which are taken as given.
- **Checks of known formulas.** Many theorems confirm textbook results (relativity, Nobel Prize results, why an OLED screen needs three colors) hold as stated. They show the theory is consistent with known physics, not that it predicts it.
- **Open.** Particle masses, the fine-structure constant (about 1/137), the amount of dark matter, and Einstein's full field equations. The theory has a mechanism for each and no number for any of them.

[docs/THEORY.md](docs/THEORY.md) labels every result this way.

## Predictions

Every prediction listed here was made earlier by someone else, so none of them is new on its own. What the theory adds is that its rules force all of them at once. Rival theories each disagree with at least one, so any single failure would rule this theory out.

- The speed of light does not depend on energy. (An earlier version of this theory said it did. Gamma-ray-burst data rule that out, so the cells were changed from a regular grid to random scattering.)
- Dark energy comes from random fluctuations in the number of cells, which gives about 10⁻¹²⁰ in Planck units and a slow drift over time.
- Neutrinoless double-beta decay happens; protons don't decay through new forces; there are no charged Higgs bosons; there is no fourth generation (already confirmed).
- Black holes ring at evenly spaced frequencies. Because each horizon cell is a qubit, the spacing for a 60-solar-mass black hole is about 15 Hz. Models with three-state cells predict about 23 Hz. This is the one number where the theory picks a value that rivals leave open.
- Black holes formed in the Big Bang with about 1.7 × 10¹¹ kg are evaporating now, at the standard Hawking rate.

Sources, experiments and what would count against each: [docs/PREDICTIONS.md](docs/PREDICTIONS.md).

## Two parts

1. **`ToEBenchmark`**, a test suite for any proposed theory of everything. It has ten tests (anomaly-free charges, neutral atoms, three colors, three generations, Newton's law, attractive gravity, E² − p² = m², valid correlations, a Bell violation), depends only on Mathlib, and proves that some known-wrong theories fail it.
2. **`EmergentPhysics`**, this theory, with a proof that it passes the suite (`ours_passes`).

The suite cannot tell whether a candidate derived its answers or typed them in. You have to read the instance to judge that.

## A preprint we checked

A December 2026 preprint says it proves a theory of everything in Lean 4, including an exact fraction for the fine-structure constant. The arithmetic checks out, but Lean also proves that a fraction of that size can get that close to any constant, so the match is not evidence. Details: [docs/EXTERNAL_CLAIMS.md](docs/EXTERNAL_CLAIMS.md).

## Build it

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
git clone https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything
cd lean4-physics-theory-of-everything
lake exe cache get && lake build
```

`Build completed successfully` means every proof has been re-checked on your machine.

## Layout

```
ToEBenchmark/      test suite for any theory (Spec.lean)
EmergentPhysics/
  PassesBenchmark  this theory passes the suite
  Foundations/     axioms; space, time, causality, entropy, conservation
  ParticlePhysics/ anomalies, Higgs, charges, colors, generations
  Derivations/     gravity, review fixes, open problems
  Predictions/     testable predictions
  KnownPhysics/    checks against textbook physics
  ExternalClaims/  checks of other published claims
docs/
  THEORY.md        full theory, every test, the skeptic review
  PREDICTIONS.md   predictions and their sources
  FOR_KIDS.md      the theory for a ten-year-old
  EXTERNAL_CLAIMS.md
```

## Contributing

The most useful contributions move a result from "with standard physics added" or "open" to "derived from the rules alone", or find a test the theory fails. CI re-checks every pull request.

## License

MIT or Apache-2.0, at your option ([MIT](LICENSE-MIT), [Apache](LICENSE-APACHE)).
