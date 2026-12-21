# What if the whole universe follows from 3 rules?

**A theory of everything, built test-first and checked line by line by a computer.**

[![Lean Action CI](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything/actions/workflows/lean_action_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-4-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-yes-purple)
![Theorems](https://img.shields.io/badge/theorems-210-brightgreen)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)
![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)

Start with three rules. A computer proof checker ([Lean 4](https://lean-lang.org)) then derives, with **210 machine-checked theorems and zero gaps**:

- **Time, space and the speed of light**, which aren't put in. Time emerges from a universe that, as a whole, never changes.
- **Wormholes = entanglement (ER = EPR)**, and a proof that you still can't use them to send messages.
- **The charges of every particle**: +2/3, −1/3, −1, 0, with no number typed in by hand.
- **Exactly 3 quark colors and 3 generations of matter**, as the smallest numbers that don't break the math.
- **Newton's law of gravity** from counting bits of information, why gravity is 10³⁶ times weaker than electricity, and **Hawking's black-hole temperature**.
- **Why your OLED TV glows red, green and blue.**
- And yes, **1 + 1 = 2**: one step for the computer, hundreds of pages in *Principia Mathematica*.

```mermaid
flowchart LR
  A1["A1 Locality<br/>cells only talk to neighbors"] --> T["Time and space<br/>emerge"]
  A1 --> C["Speed of light<br/>causality, no-signaling"]
  A1 --> F["Conservation laws<br/>Gauss, Kirchhoff, Newton III"]
  A2["A2 Finite capacity<br/>each cell is one qubit"] --> E["Entanglement entropy<br/>area law, monogamy"]
  A2 --> G["Gravity<br/>Newton, black holes, Friedmann"]
  A3["A3 Consistency<br/>no anomalies, one Higgs, minimal"] --> P["Particle charges<br/>3 colors, 3 generations"]
  P --> O["Atoms, light,<br/>OLED screens"]
```

## The three rules

1. **Locality.** The universe is a network of tiny cells, and each cell is only affected by its neighbors.
2. **Finite capacity.** Each cell is a single qubit: it holds at most one bit of entanglement.
3. **Consistency.** The quantum theory on the cells must not contradict itself, and nature uses the smallest content that works.

Gravity needs no extra hypothesis: it follows from rule 2 plus standard quantum field theory and thermodynamics. Everything else is a theorem.

## It makes predictions that could prove it wrong

A theory that only explains the past can't lose. This one sticks its neck out, with a Lean derivation for each prediction:

- **The size of dark energy: Λ ≈ 10⁻¹²⁰** in Planck units, from random fluctuations in the number of cells. It's within a factor of 1000 of the measured value, where standard quantum field theory is off by a factor of 10¹²⁰. It also predicts dark energy drifts slowly, which DESI can test.
- **Neutrinos are their own antiparticles**, so neutrinoless double-beta decay must be found.
- **Protons don't decay through new forces**, so Hyper-Kamiokande should see nothing.
- **No charged Higgs bosons** at the LHC.
- **Light speed is the same at every energy.** Our first version said otherwise. Lean and gamma-ray-burst data showed it was wrong, and the fix (randomly scattered cells) led to the dark-energy prediction above.
- Already confirmed: no fourth generation of matter (LEP), and gravity is no faster than light (GW170817).

Bolder ones (each was predicted before by an existing idea; see the [honest scorecard](docs/PREDICTIONS.md#honest-scorecard-who-predicted-these-first) for who, and what the package adds):

- **Black holes ring like a comb** (an old idea from Bekenstein and Mukhanov, which the bit rule forces). Horizons are made of whole bits, so a merger's ringdown should carry evenly spaced lines, about 15 Hz apart (one qubit per step, versus about 23 Hz if horizon units were three-state) for a LIGO-sized black hole, right in the band LIGO can hear.
- **Black holes born in the Big Bang, weighing about as much as a mountain, should be exploding right now.**
- **Black holes can't fade away smoothly.** The last one leaves as a single quantum.
- **No 1-metre device can ever store more than about 10⁷⁰ bits, and 1 kg can compute at most about 5 × 10⁵⁰ operations per second.**
- **Dark energy has always been comparable to matter**, which answers the "why now?" puzzle.
- **The observable universe holds at most about 10¹²³ bits.**

Details, experiments and kill conditions: [docs/PREDICTIONS.md](docs/PREDICTIONS.md).

## Two things in one repo

1. **`ToEBenchmark`: a test suite for *any* theory of everything.** Ten tests every candidate must pass: no gauge anomalies, the observed particle charges, neutral atoms, 3 colors, 3 generations, Newton's law, attractive gravity, E² − p² = m², valid correlations, and a Bell-inequality violation. It depends only on Mathlib, so anyone can plug in their own theory. It also proves that known-wrong theories fail: quarks-only charge, local hidden variables, four colors.
2. **`EmergentPhysics`: our candidate theory**, with a proof that it passes the whole suite (`ours_passes`).

Got a theory of everything? Build a `Candidate` and prove `Passes`. The suite can't tell derived outputs from typed-in ones, so readers judge that from how the instance is built.

## We fact-checked another "theory of everything proven in Lean"

A December 2026 preprint claims a theory of everything proven in Lean 4, including the fine-structure constant as an exact fraction. We checked it in Lean. The arithmetic is right, but the match is not evidence: a much simpler fraction fits just as well, and Lean proves that a fraction that size can match *any* constant that closely. Its own data file says a "pass" can include adverse observations. One idea was good, exact conservation on a lattice, so we adopted it. Full verdicts: [docs/EXTERNAL_CLAIMS.md](docs/EXTERNAL_CLAIMS.md).

## Why trust it?

- **Every claim is a theorem the computer checks.** No hand-waving, no "it can be shown that".
- **Failures are kept.** When a version of the theory was wrong, Lean proved the counterexample, the theory was fixed, and the failure stays in the repo as a regression test. Example: the first version let wormholes carry messages faster than light, and Lean caught it.
- **One concrete toy universe obeys all the core rules at once**, so they can't contradict each other.
- **A skeptic review is built in.** [docs/THEORY.md](docs/THEORY.md) lists what is derived, what is only a mechanism, and what is still open.

## Is this *the* theory of everything?

Honest answer: **no one can prove that with a computer**. Lean proves that the results *follow from* the rules. Whether the rules describe *our* universe is a question for experiments.

What's still open: why particles have the masses they do, the value of the fine-structure constant (≈ 1/137), how much dark matter and dark energy there is, and Einstein's full field equations. The theory gives a mechanism for each, but no predicted numbers yet. That's where you come in.

## Try it in 60 seconds

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
git clone https://github.com/kaustubhsardar-art/lean4-physics-theory-of-everything
cd lean4-physics-theory-of-everything
lake exe cache get && lake build
```

If it prints `Build completed successfully`, your computer has just re-checked every proof.

## Explore

| | |
|---|---|
| [docs/FOR_KIDS.md](docs/FOR_KIDS.md) | The whole theory as a story a 10-year-old can follow |
| [docs/PREDICTIONS.md](docs/PREDICTIONS.md) | Testable predictions and what would refute the theory |
| [docs/EXTERNAL_CLAIMS.md](docs/EXTERNAL_CLAIMS.md) | Other theory-of-everything claims, checked in Lean |
| [docs/THEORY.md](docs/THEORY.md) | Axioms, the coverage map of all physics, every test, the skeptic review |
| [EmergentPhysics/](EmergentPhysics) | The Lean proofs |

```
ToEBenchmark/      the theory-agnostic test suite (Spec.lean)
EmergentPhysics/
  PassesBenchmark  our theory passes the suite
  Foundations/     the axioms and what emerges: space, time, causality, entropy, conservation
  ParticlePhysics/ anomalies, Higgs, charges, colors, generations
  Derivations/     gravity, review fixes, open problems with mechanisms
  Predictions/     testable predictions, from dark energy to exploding black holes
  KnownPhysics/    relativity, Newton, waves, Nobel Prize results, OLED screens
  ExternalClaims/  Lean checks of other published theory-of-everything claims
```

## Contribute

Open problems are listed in [docs/THEORY.md](docs/THEORY.md#coverage-map-how-each-area-of-physics-fits). The best contributions turn a **Mechanism** row into a **Derived** one, or find a new failure (a SUPERSEDED test) that forces a better theory. Lean checks every pull request in CI.

If this made you think, star the repo so others can find it.

## License

Dual licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.

---

Keywords: theory of everything, Lean 4, Mathlib, formal verification, machine-checked physics, emergent spacetime, emergent time, ER = EPR, quantum gravity, entropic gravity, Standard Model, anomaly cancellation, Page–Wootters, causal sets, holography.
