# A Lean 4 benchmark for theories of everything, and one candidate that passes it

[![Lean Action CI](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-4-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-yes-purple)
![Theorems](https://img.shields.io/badge/theorems-230-brightgreen)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)

This repo has two parts. `ToEBenchmark` is a test suite any proposed theory of everything can be run through. `EmergentPhysics` is one candidate, an experiment: start from three short rules about a universe made of qubits, and see how much known physics can be derived from them, with every step checked by the [Lean 4](https://lean-lang.org) proof assistant. When a version of the theory failed a test, it was changed, and the failing version was kept as a regression test.

It has 230 theorems, no `sorry`, and only Lean's standard axioms.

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

### New predictions

These come from one fact: each horizon cell is a qubit, so a black hole's entropy is a whole number of bits. Bekenstein and Mukhanov proposed in 1995 that horizon area comes in steps of a size they left open; this theory fixes the size.

1. Black holes ring at evenly spaced frequencies, 14 to 16 Hz apart for a 60-solar-mass remnant. Three-state horizon cells, as in some loop-gravity work, would give about 23 Hz. Classical general relativity gives no comb.
2. The lightest possible black hole is 0.235 Planck masses, about 5 micrograms.
3. Black-hole masses come in a ladder: M₁, √2 M₁, √3 M₁, …
4. The fourth line of a black hole's emission spectrum is the brightest.

### Results the theory reproduces

Others predicted these first, so they are tests the theory must pass rather than discoveries.

- Light travels at the same speed at every energy.
- Dark energy is about 10⁻¹²⁰ in Planck units and drifts slowly.
- Neutrinos are their own antiparticles, so neutrinoless double-beta decay happens.
- Protons do not decay through new forces.
- There are no charged Higgs bosons and no fourth generation of matter (the second is confirmed).
- Gravity travels no faster than light (confirmed by GW170817).
- Black holes formed in the Big Bang with about 1.7 × 10¹¹ kg are exploding now.
- A 1 m device stores at most about 10⁷⁰ bits; 1 kg computes at most about 5 × 10⁵⁰ operations per second.

### What would rule it out

- A smooth, high-quality black-hole ringdown with no comb near the predicted spacing.
- Light speed that depends on energy.
- Dark energy that is exactly constant.
- Proton decay at grand-unification rates, a charged Higgs boson, or a fourth generation.
- Any faster-than-light signal.
- Neutrinos shown to be Dirac particles.

Sources, caveats and Lean theorem names: [docs/PREDICTIONS.md](docs/PREDICTIONS.md).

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

## How this was made

The Lean code and docs were written with heavy help from an AI assistant (Claude), directed and reviewed by the author. Lean checks every proof, so the AI cannot slip in a false theorem. It can still misstate what a theorem means physically, as the nats-for-bits errors in the superseded tests show, so read the statements, not just the green check.

## License

MIT or Apache-2.0, at your option ([MIT](LICENSE-MIT), [Apache](LICENSE-APACHE)).
