# A Lean 4 benchmark for theories of everything, and one candidate that passes it

[![Lean Action CI](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-4-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-yes-purple)
![Theorems](https://img.shields.io/badge/theorems-302-brightgreen)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)

This repo has two parts. `ToEBenchmark` is a test suite any proposed theory of everything can be run through. `EmergentPhysics` is one candidate, an experiment: start from three short rules about a universe made of qubits, plus one stated assumption about each cell's algebra, and see how much known physics can be derived from them, with every step checked by the [Lean 4](https://lean-lang.org) proof assistant. When a version of the theory failed a test, it was changed, and the failing version was kept as a regression test.

It has 321 theorems (count with `scripts/count_theorems.sh`), no `sorry`, and only Lean's standard axioms.

## What this is, and is not

It is a set of rules plus Lean proofs that the listed results follow from them and from the stated physics inputs. It is not yet a dynamical theory: the only dynamics built on the cells is a U(1) gauge field (quantum link model) that keeps Gauss's law on any cell graph (tests 125 to 126b), and SU(2) and SU(3) link terms shown gauge invariant (127, 127b); the full Standard Model is not. Of the theorems, about a quarter are one-tactic numeric checks (`scripts/classify_theorems.py`). The weaknesses are listed in [docs/REVIEW.md](docs/REVIEW.md).

## Starting assumptions

The question behind each rule is the same: what is the least you have to assume to get any physics at all? Three rules answer it. Beyond them the theory uses one premise (the second law) and one scale (the cell area), listed below.

**Rule 1. Locality.** The universe is a collection of small quantum systems (cells), and each cell interacts directly with only a few others.
- Why: if everything interacted with everything, nothing could be separated from anything else, and there would be no causes and effects to speak of.
- Form: no space and no time are assumed. "Neighbor" means "interacts directly", so the cells and their interactions form a graph, and distance is the number of hops between two cells. Space is that graph seen from far away. The universe as a whole is one timeless state, because there is no outside clock to measure it against; time is read off from correlations inside it (Page and Wootters).
- Gives: a speed limit (one hop at a time), causal order, conservation laws, emergent time.
- Open: a random graph does not have to look like smooth 3+1 dimensional space from far away. The Lorentz result here (C2) assumes the cells are sprinkled into a flat background, as in causal set theory (Bombelli, Henson and Sorkin), and is proved only in 1+1D. Getting the dimension and smoothness out of the graph itself is not done.

**Rule 2. Finite capacity.** A finite region holds finite information.
- Why: infinite information in a box would collapse into a black hole, and black hole entropy is finite (Bekenstein). The smallest unit that can hold information and be quantum is one qubit.
- Form: each cell is one qubit, so it can share at most one bit of entanglement. A point of the Standard Model needs 90 fermionic modes, so a field site is a cluster of at least 90 cells (test 124).
- Gives: limits on entanglement, the area law, and with the second law, black-hole thermodynamics and gravity (Jacobson, test 123).

**Rule 3. Consistency, then economy.** The theory must not contradict itself, and among consistent options it takes the smallest.
- Why: a gauge anomaly breaks the symmetry that removes unphysical states, so the theory gives negative probabilities. Choosing the smallest content is what makes the theory predict rather than fit.
- Form: no gauge anomalies, chiral matter, one Higgs field, a neutral vacuum; among such theories, the smallest representation for each field, then the fewest states, then the smallest gauge group.
- Gives: the gauge group (by fewest states), particle charges, 3 colors, 3 generations, Majorana neutrinos.

**Premise used beyond the rules:** the second law. An equilibrium horizon has maximum entropy, so every horizon cell holds a full bit (test 116).

**One scale:** the cell area ℓ². Gravity follows Jacobson (1995): heat flow equals temperature times entropy change on every local horizon, with the Unruh temperature, gives Einstein's equations, and full cells fix Newton's constant by ℓ² = 4 ln 2 · Għ/c³ (test 123). Test 116 is the same relation read backwards, not a second result.

**The gauge group is chosen, not assumed.** Rule 3 asks for anomaly freedom, chirality, one Higgs that gives every fermion its mass and an unbroken U(1), then the fewest states and then the smallest group. Fewest states is not taste: under rule 2 every state costs cells (124c). Among U(1) × SU(2) × SU(N) and SU(5) this picks the Standard Model: colourless theories exist (24 630 found by scripts/colorless_search.py) but need at least 16 states (121, 121b), the Standard Model needs 15, and SU(5) also 15 but is twice as large. The 16-state bound holds for SU(2) × U(1)ᵏ too, and a U(1) × U(1) search finds nothing (scripts/abelian_search.py). The small-group facts used are proved (118 to 119c); the completeness of Cartan's classification and the exceptional algebras are cited. The old cell-algebra input ℂ ⊕ ℍ ⊕ M₃(ℂ) (A4) is now a check: its symmetry group, cut by anomaly freedom (C3, 115), is the group rule 3 picks.

**Open:** a proof over every gauge group, not only the family searched; masses and couplings beyond the few listed below; how many primordial black holes formed: the cells' own fluctuations make none (D4), so the dark matter candidate D3 needs an outside early-universe input; one-bit relics are ruled out (N2b). Full list under Open research problems in THEORY.md.

```mermaid
flowchart LR
  A1["Rule 1: Locality<br/>(interaction graph)"] --> T["distance, time, causal order,<br/>conservation laws"]
  A2["Rule 2: Finite capacity"] --> E["entanglement limits,<br/>area law"]
  A2 --> H["+ second law"] --> G["black holes"]
  A3["Rule 3: Consistency<br/>+ fewest states"] --> GG["gauge group"]
  A3 --> P["charges, 3 colors,<br/>3 generations"]
  H --> GR["gravity (Jacobson)"]
```

## What is derived, and how strongly

The results are not all equally strong, and it matters which is which.

- **Derived from the rules alone.** Particle charges (+2/3, −1/3, −1, 0) follow from anomaly cancellation plus the Higgs couplings. Three colors and three generations are the smallest numbers that pass the consistency and CP-violation tests. Entanglement links cannot carry messages (no-signalling only; the ER = EPR geometry picture is not derived). The one-bit sharing limit is a reformulation of A2 (test 95 proves they are equivalent). Charge is conserved on any network of cells.
- **Derived from the rules (fewest states, within the family searched).** The gauge group U(1) × SU(2) × SU(3) and the 12 force carriers.
- **Derived with an extra assumption.** A first moment follows if the clock is a bounded, injective record of moments, which goes beyond A2; the result is a minimal moment, not a unique one.
- **Derived with standard physics added.** Newton's law, Hawking's black-hole temperature and the Friedmann equation use the qubit rule together with ordinary thermodynamics and quantum field theory results, which are taken as given. Einstein's equations follow Jacobson's horizon-thermodynamics argument (its algebraic core, the Raychaudhuri integration and the Planck form of the Unruh spectrum proved, 123b to 123d; the Unruh temperature from the accelerated path with no cited step, 123d to 123k; the Raychaudhuri equation from geodesic deviation, 123g to 123i), with the Unruh temperature as input; the cell area fixes G (test 123). Verlinde's entropic step, used before, is superseded.
- **Checks of known formulas.** Many theorems confirm textbook results (relativity, Nobel Prize results, why an OLED screen needs three colors) hold as stated. They show the theory is consistent with known physics, not that it predicts it.
- **Open.** Particle masses, the fine-structure constant (about 1/137), dark matter (what it is and how much), and Einstein's full field equations. The theory has a mechanism for each and no number for any of them.

[docs/THEORY.md](docs/THEORY.md) labels every result this way.

## Predictions

### New predictions

These use the rules plus physics: Bekenstein-Mukhanov area quantization, full horizon cells (derived from rule 2 and the second law, test 116), the Hawking spectrum, and ω = ΔM/ħ. So a black hole's entropy is a whole number of bits. Bekenstein and Mukhanov proposed in 1995 that horizon area comes in steps of a size they left open; full cells fix the size (g = 2).

1. Black holes absorb and emit only at evenly spaced frequencies, 14 to 16 Hz apart for a 60-solar-mass remnant: a comb of absorption lines in their response, not their classical ringing tones. Three-state horizon cells, as in some loop-gravity work, would give 23 to 24 Hz. Classical general relativity gives no comb.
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

- Any energy dependence of the speed of light in gamma-ray timing (LHAASO, CTA, Fermi). Random cells keep every frame equivalent, so the theory allows none. Testable now.

- No absorption comb near the predicted spacing in a high-quality ringdown or echo search (the comb is in the black hole's response, not its classical quasinormal tones), but only if the lines are narrower than their spacing (Γ < Δf, i.e. Q > f/Δf). The line width is now computed (N1b, N1c): the emission rate divided by the spacing is π²/(120 ln² 2) ≈ 0.17 for every mass, so the lines stay separate (about 0.33 once Page's greybody factors for photons and gravitons are included, N1d).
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
