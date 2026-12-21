# A Lean 4 benchmark for theories of everything, and one candidate that passes it

[![Lean Action CI](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-4-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-yes-purple)
![Theorems](https://img.shields.io/badge/theorems-261-brightgreen)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)

This repo has two parts. `ToEBenchmark` is a test suite any proposed theory of everything can be run through. `EmergentPhysics` is one candidate, an experiment: start from three short rules about a universe made of qubits, plus one stated assumption about each cell's algebra, and see how much known physics can be derived from them, with every step checked by the [Lean 4](https://lean-lang.org) proof assistant. When a version of the theory failed a test, it was changed, and the failing version was kept as a regression test.

It has 261 theorems (count with `scripts/count_theorems.sh`), no `sorry`, and only Lean's standard axioms.

## Starting assumptions

The question behind each rule is the same: what is the least you have to assume to get any physics at all? Three rules answer it, and two extra inputs are listed separately because they are not forced by anything deeper.

**Rule 1. Locality.** The universe is a collection of small quantum systems (cells), and each cell interacts directly with only a few others.
- Why: if everything interacted with everything, nothing could be separated from anything else, and there would be no causes and effects to speak of.
- Form: no space and no time are assumed. "Neighbor" means "interacts directly", so the cells and their interactions form a graph, and distance is the number of hops between two cells. Space is that graph seen from far away. The universe as a whole is one timeless state, because there is no outside clock to measure it against; time is read off from correlations inside it (Page and Wootters).
- Gives: a speed limit (one hop at a time), causal order, conservation laws, emergent time.
- Open: a random graph does not have to look like smooth 3+1 dimensional space from far away. The Lorentz result here (C2) assumes the cells are sprinkled into a flat background, as in causal set theory (Bombelli, Henson and Sorkin), and is proved only in 1+1D. Getting the dimension and smoothness out of the graph itself is not done.

**Rule 2. Finite capacity.** A finite region holds finite information.
- Why: infinite information in a box would collapse into a black hole, and black hole entropy is finite (Bekenstein). The smallest unit that can hold information and be quantum is one qubit.
- Form: each cell is one qubit, so it can share at most one bit of entanglement.
- Gives: limits on entanglement, the area law, and with the second law, black-hole thermodynamics.

**Rule 3. Consistency, then economy.** The theory must not contradict itself, and among consistent options it takes the smallest.
- Why: a gauge anomaly breaks the symmetry that removes unphysical states, so the theory gives negative probabilities. Choosing the smallest content is what makes the theory predict rather than fit.
- Form: no gauge anomalies, one Higgs field, a neutral vacuum, minimal particle content.
- Gives, with input A4: particle charges, 3 colors, 3 generations, Majorana neutrinos.

**Extra inputs, not derived:**
- A4: each cell's internal algebra is ℂ ⊕ ℍ ⊕ M₃(ℂ). Its symmetries are U(1) × SU(2) × U(3), which Lean proves (C3). The extra U(1) in U(3) is then removed by rule 3: with minimal content, any U(1) other than hypercharge is anomalous (test 115). This replaces the unimodularity assumption of Connes' approach. Rule 3 only says which charges are consistent once the group is given.
- H, now derived (test 116): an equilibrium horizon has maximum entropy, rule 2 caps n cells at n ln 2, so every horizon cell is full and one bit takes 4 ln 2 Planck areas. The premise used is the second law.
- A4 partly reduced. Proved from scratch inside the SU(n) family (tests 118 to 118g): SU(1) is trivial, SU(2) is the smallest non-abelian SU(n) and has only real traces (pseudo-real), and SU(n) has a complex fundamental representation exactly when n ≥ 3, so SU(3) is the smallest that can carry chiral quarks. The orthogonal and symplectic families are handled too (119 to 119c): their defining representations have real traces, and the only orthogonal algebras with complex spinors have dimension at least 15, more than SU(3)'s 8. Still cited: that these families plus five exceptional algebras are the complete list, and that among the exceptional ones only E6 (dimension 78) has complex representations. The "three kinds" now follow from a minimality principle inside rule 3, for groups of the form U(1) × SU(2) × SU(N) and SU(5): ask for anomaly freedom, chirality, one Higgs that gives every fermion mass, and an unbroken U(1), then take the fewest states and then the smallest group. Colourless theories exist (scripts/colorless_search.py finds 24 630) but need at least 16 states (tests 121, 121b); the Standard Model needs 15; SU(5) also needs 15 but is larger (24 against 12). Outside this family: the 16-state bound also holds for SU(2) × U(1)ᵏ (two doublets stay a conjugate pair under every U(1)), and a search of U(1) × U(1) (scripts/abelian_search.py, charges up to 4, up to 8 states) finds no theory at all. Still open: a proof for every group, and the cited Cartan facts.

What the rules do not give (full list under Open research problems in THEORY.md): the gauge group (A4), the masses and couplings beyond the few listed below, relics (ruled out: the cells shrink uncertainty at high momentum, the opposite of the GUP that relics need, N2c), dark matter (primordial black holes of 10¹⁷ to 10²² g are allowed and survive, D3, but their amount is not predicted), and why the cell algebra is that algebra.

```mermaid
flowchart LR
  A1["Rule 1: Locality<br/>(interaction graph)"] --> T["distance, time, causal order,<br/>conservation laws"]
  A2["Rule 2: Finite capacity"] --> E["entanglement limits,<br/>area law"]
  A2 --> H["+ second law"] --> G["black holes"]
  A4["Input A4: cell algebra"] --> GG["gauge group"]
  GG --> A3["Rule 3: Consistency"]
  A3 --> P["charges, 3 colors,<br/>3 generations"]
```

## What is derived, and how strongly

The results are not all equally strong, and it matters which is which.

- **Derived from the rules alone.** Particle charges (+2/3, −1/3, −1, 0) follow from anomaly cancellation plus the Higgs couplings. Three colors and three generations are the smallest numbers that pass the consistency and CP-violation tests. Entanglement links cannot carry messages (no-signalling only; the ER = EPR geometry picture is not derived). The one-bit sharing limit is a reformulation of A2 (test 95 proves they are equivalent). Charge is conserved on any network of cells.
- **Derived from the rules plus A4.** The gauge group U(1) × SU(2) × SU(3) and the 12 force carriers. A4 gives U(1) × SU(2) × U(3); rule 3 removes the extra U(1), because with minimal content it would be anomalous (test 115).
- **Derived with an extra assumption.** A first moment follows if the clock is a bounded, injective record of moments, which goes beyond A2; the result is a minimal moment, not a unique one.
- **Derived with standard physics added.** Newton's law, Hawking's black-hole temperature and the Friedmann equation use the qubit rule together with ordinary thermodynamics and quantum field theory results, which are taken as given. Gravity is consistent with entropic gravity: Verlinde's entropy step is a stated hypothesis, not derived.
- **Checks of known formulas.** Many theorems confirm textbook results (relativity, Nobel Prize results, why an OLED screen needs three colors) hold as stated. They show the theory is consistent with known physics, not that it predicts it.
- **Open.** Particle masses, the fine-structure constant (about 1/137), dark matter (what it is and how much), and Einstein's full field equations. The theory has a mechanism for each and no number for any of them.

[docs/THEORY.md](docs/THEORY.md) labels every result this way.

## Predictions

### New predictions

These use the rules plus physics: Bekenstein-Mukhanov area quantization, full horizon cells (derived from rule 2 and the second law, test 116), the Hawking spectrum, and ω = ΔM/ħ. So a black hole's entropy is a whole number of bits. Bekenstein and Mukhanov proposed in 1995 that horizon area comes in steps of a size they left open; full cells fix the size (g = 2).

1. Black holes ring at evenly spaced frequencies, 14 to 16 Hz apart for a 60-solar-mass remnant. Three-state horizon cells, as in some loop-gravity work, would give 23 to 24 Hz. Classical general relativity gives no comb.
2. The lightest possible black hole is 0.235 Planck masses, about 5 micrograms.
3. Black-hole masses come in a ladder: M₁, √2 M₁, √3 M₁, …
4. The fourth line of a black hole's emission spectrum is the one nearest the 2.821 kT Wien peak (line strengths are not computed).

### Results the theory reproduces

Others predicted these first, so they are tests the theory must pass rather than discoveries.

- Light travels at the same speed at every energy (frame independence proved only in 1+1D, for Poisson count statistics).
- Dark energy is about 10⁻¹²² in Planck units, within a factor of 3 (P2b, using the Hubble volume) of the measured value, and drifts slowly.
- Neutrinos are their own antiparticles (Majorana): minimality adds no right-handed neutrino, so masses come from the Weinberg operator, and neutrinoless double-beta decay happens.
- Protons do not decay through new forces.
- There are no charged Higgs bosons and no fourth generation of matter (the second is confirmed).
- Gravity travels no faster than light (confirmed by GW170817).
- Black holes formed in the Big Bang with about 1.7 × 10¹¹ kg are exploding now.
- A 1 m device stores at most about 10⁷⁰ bits; 1 kg computes at most about 5 × 10⁵⁰ operations per second.

### What would rule it out

- No comb near the predicted spacing in a high-quality ringdown, but only if the lines are narrower than their spacing (Γ < Δf, i.e. Q > f/Δf). The line width is now computed (N1b, N1c): the emission rate divided by the spacing is π²/(120 ln² 2) ≈ 0.17 for every mass, so the lines stay separate (about 0.33 once Page's greybody factors for photons and gravitons are included, N1d).
- Light speed that depends on energy.
- Dark energy: a bound |w + 1| < 0.05 is consistent. DESI-style w0wa evidence for a drift larger than the fluctuation size, at more than 5σ, would rule it out.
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
