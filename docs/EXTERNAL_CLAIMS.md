# External claims: testing other theories of everything in Lean

Anyone can say their theory of everything is "proven in Lean". This page checks such claims with the same machine that checks our own work. Every verdict below is a Lean theorem in [`EmergentPhysics/ExternalClaims/`](../EmergentPhysics/ExternalClaims).

## Smithian Fold Theory (M. Smith, Ernos Labs)

**Source:** "Theory of Everything Proven in Lean 4 — Smithian Fold Theory", Zenodo, [10.5281/zenodo.25120662](https://doi.org/10.5281/zenodo.25120662), v0.12, December 2026. Self-published preprint, not peer reviewed.

**What it claims:** that all of mathematics and the constants of physics follow from "One" through a "Fold construction" with zero free parameters; 84,246 Lean results with zero axiom dependencies; 2,379 empirical validations; and the fine-structure constant 1/α = 503846395469/3676744786.

| # | Claim | What Lean shows | Verdict | Theorem |
|---|---|---|---|---|
| 12a | 1/α = 503846395469/3676744786 lies in the CODATA 2022 band 137.035999177 ± 0.000000021 | True: the fraction is 137.03599917718… | Arithmetic correct | `sft_alpha_in_band` |
| 12b | That match is evidence for the theory | The much simpler fraction 11320955/82613 (5-digit denominator) also lies in the band | Not evidence | `small_fraction_in_band` |
| 12c | Matching a constant to many digits is hard | For *any* number and any bound n, a fraction with denominator ≤ n lands within 1/((n+1)·den). A 10-digit denominator can match any constant to about 20 digits | Matching is cheap; only the derivation matters | `any_constant_has_close_fraction` |
| 13a | Exact local conservation on a lattice | True for antisymmetric flux; adopted into our theory | Confirmed, adopted | `charge_conserved` |
| 13b | Conservation holds for any flux | False: a non-antisymmetric flux creates charge from nothing | The condition matters | `nonantisymmetric_flux_fails` |

### Claims Lean cannot settle

- **"84,246 results with zero axiom dependencies."** That means the results are computations or definitional unfoldings. Lean confirms numbers follow from definitions. It cannot confirm that a definition named after a physical quantity *is* that quantity; that modeling step is outside any proof checker.
- **"2,379 empirical validations."** The preprint's own data file states: *"A pass can preserve a mixed, null or adverse observation."* A pass can therefore include an observation that went against the theory, so the count is not evidence.
- **Internal inconsistencies.** The record itself notes twelve historical certificate manifests that differ from the published inputs.

### Bottom line

The arithmetic checks out, and one idea (exact lattice conservation) is good enough that we adopted it. The headline claim, a derived fine-structure constant, is not supported: Lean proves that hitting the CODATA band with a fraction this size is not surprising for *any* constant.

## Add a claim

Found another "theory of everything proven in Lean"? Two ways to test it:

1. **State its claims as Lean theorems** in `EmergentPhysics/ExternalClaims/`, as above, with a true theorem for each supported claim and a proved counterexample for each unsupported one.
2. **Run it through the benchmark.** Build a `ToEBenchmark.Candidate` from its outputs and try to prove `Passes`. Any test it can't meet is a concrete gap.
