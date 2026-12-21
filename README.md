# anomaly_sm

A test-driven, machine-checked physics framework in Lean 4 + Mathlib.

Each physical claim is a Lean theorem. When a claim fails, Lean proves the
counterexample, the theory is revised, and the failure stays as a regression
test. See [THEORY.md](THEORY.md) for the current theory and the full test log, and [FOR_KIDS.md](FOR_KIDS.md) for a plain-language explanation.

Covered so far:

- Standard Model: anomaly cancellation for one generation; anomaly freedom plus a charged electron fixes the hypercharge ratios.
- Emergent spacetime: locality on a discrete substrate gives a light cone.
- ER = EPR: entanglement bridges shape geometry but cannot signal.
- Entanglement entropy as bridge count: complement symmetry, subadditivity, monogamy.
- Special relativity, Newton's laws, electrostatics and circuits, weak decay.

## Build

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

Lean proves that these laws follow from the stated axioms. Whether the axioms describe nature is a question for experiment.
