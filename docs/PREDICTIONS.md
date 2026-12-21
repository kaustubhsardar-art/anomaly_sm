# Predictions you can test

A theory that only explains what we already know can't lose. These predictions follow from the three axioms, each with a Lean derivation in [`EmergentPhysics/Predictions/`](../EmergentPhysics/Predictions/Predictions.lean), and each names an experiment that could prove the theory **wrong**.

| # | Prediction | Follows from | Experiment that could refute it | Status (Dec 2026) |
|---|---|---|---|---|
| P1 | Light speed does **not** depend on energy, at any energy | A1 with randomly sprinkled cells: no preferred frame, so exact Lorentz symmetry | Gamma-ray burst timing (Fermi, LHAASO, CTA): any confirmed energy-dependent delay refutes the theory | Consistent: no delay seen; LHAASO's GRB 221009A pushes linear effects beyond 10× the Planck energy |
| P2 | Dark energy is set by cell-count fluctuations: Λ ~ 1/√V ≈ 10⁻¹²⁰ in Planck units, and it slowly fluctuates instead of being exactly constant | Random sprinkling: N cells fluctuate by √N (Sorkin's "everpresent Λ") | DESI, Euclid and Rubin measuring w(z); a precise w = −1 with no drift at all would count against it | Matches the measured 2.9 × 10⁻¹²² within a factor of 1000 (naive QFT is off by 10¹²⁰); the DESI hints of a drifting w fit this picture |
| P3 | Neutrinos are their own antiparticles, so neutrinoless double-beta decay happens | A3 minimality: no right-handed neutrino, so mass comes from the Weinberg term, which violates lepton number by 2 | LEGEND-1000, nEXO, KamLAND-Zen | Pending: not yet seen; a definitive null at the inverted-hierarchy scale and beyond would be strong evidence against |
| P4 | Protons do not decay through new gauge bosons | A3 minimality: no grand-unification bosons, and every allowed mass term conserves baryon number | Hyper-Kamiokande, DUNE searching for p → e⁺π⁰ | Pending: never seen so far, as predicted |
| P5 | No charged Higgs bosons exist | A3: exactly one Higgs doublet leaves one neutral Higgs and nothing else | LHC searches for H± | Pending: none found so far, as predicted |
| P6 | No fourth generation of matter | 3 is the smallest number with CP violation (minimality) | Z-boson width (counts light neutrinos), LHC | Confirmed: LEP measured 2.98 ± 0.01 light neutrino types |
| P7 | Gravity travels no faster than light | A1: causality holds for every field on the cells (3b) | Gravitational waves vs light from the same source | Confirmed: GW170817, speeds agree to 1 part in 10¹⁵ |

## Bolder predictions

Each follows from the axioms in a few steps, with a Lean check in [`Predictions/Bold.lean`](../EmergentPhysics/Predictions/Bold.lean).

| # | Prediction | Reasoning | How to test |
|---|---|---|---|
| P8 | **Black holes cannot fade away smoothly.** Evaporation ends with a final single quantum, at about a seventh of the Planck mass | A horizon holds N = 16πGM²/(ħc) bits, and by A2 bits come whole, so N ≥ 1 sets a minimum mass | Indirect: the end state of primordial black holes (P9) |
| P9 | **Black holes born in the Big Bang with about 1.7 × 10¹¹ kg (a mountain's mass) are exploding right now, at the standard Hawking rate** | Hawking lifetime t = 5120πG²M³/(ħc⁴) equals the age of the universe for that mass. A3 minimality allows no hidden "dark charge", so nothing slows or stores up the explosions | Gamma-ray observatories (HAWC, LHAASO, Fermi) and neutrino telescopes. As reported in 2025–26: no confirmed explosion yet; the KM3NeT 220 PeV neutrino (Feb 2023) has been proposed as one. A "dark charge" model (UMass Amherst) predicts frequent nearby blasts, about one per decade. **If such frequent blasts are seen, A3's minimality is in trouble** |
| P10 | **No device 1 m across can ever store more than about 10⁷⁰ bits** | A2 with holography: information scales with surface area, not volume | A hard ceiling for any future storage technology |
| P11 | **One kilogram can compute at most about 5 × 10⁵⁰ operations per second** | Quantum speed limit (Margolus–Levitin) for energy mc² | A hard ceiling for any future computer |
| P12 | **Dark energy has always been comparable to matter**, which answers "why is it about the same as matter *now*?" | Λ ~ 1/√V with spacetime volume V ~ t⁴ gives Λ ~ 1/t², the same scaling as H² | Measure dark energy's history (DESI, Euclid). Early-universe data limit how big it could have been, so this is a real risk |
| P13 | **The whole observable universe holds at most about 10¹²³ bits** | The bit count on the cosmic horizon | A cap on the information content of everything we can ever see |

## Honest scorecard: who predicted these first

Fair criticism: none of P1–P15 is new on its own. Each was predicted before by an existing idea (Hawking radiation, the Standard Model, holography, causal sets). Here is the source of each:

| # | Already predicted by |
|---|---|
| P1 | Special relativity (Einstein 1905); causal sets (Bombelli, Lee, Meyer, Sorkin 1987) |
| P2 | Sorkin, "everpresent Λ" (1990s) |
| P3 | Weinberg operator (1979); a common expectation |
| P4 | The Standard Model without grand unification |
| P5 | The Standard Model (one Higgs doublet) |
| P6 | The Standard Model fits; LEP measurement |
| P7 | General relativity |
| P8 | Bekenstein-style Planck remnants |
| P9 | Hawking (1974) |
| P10 | Bekenstein bound (1981), holography ('t Hooft, Susskind) |
| P11 | Margolus–Levitin (1998), Lloyd (2000) |
| P12 | Sorkin (1990s) |
| P13 | Holographic bound (Bousso 1999) |
| P14 | Bekenstein–Mukhanov area quantization (1995), which leaves the degeneracy g free. **This theory fixes g = 2** (A2: each cell is a qubit), while Hod and loop-gravity proposals use g = 3. That gives about 15 Hz here versus about 23 Hz for g = 3, a factor log 3 / log 2 ≈ 1.58 (Lean: `bits_vs_trits`). This is the one number the theory pins where a rival picks differently |
| P15 | Page (1993) |

What this theory adds is not a new number but a **package**. Its three axioms force all fifteen at once, and they cannot be split. Rival theories each break at least one row: most grand unified theories predict proton decay (P4) and extra Higgs bosons (P5); many quantum-gravity models with a regular lattice predict an energy-dependent light speed (P1); a fixed cosmological constant predicts no Λ fluctuation (P2, P12); a right-handed neutrino with only Dirac mass predicts no neutrinoless double-beta decay (P3). So any one of those observations would rule this theory out, while none of them alone would rule out its rivals. A truly new, unique number is still an open goal; until one exists, read P1–P15 as tests the theory can fail, not as discoveries.

## Two checks from outside readers

- **P15 assumes a fixed number of particle types.** The 64.6% lifetime fraction uses a mass-loss rate ∝ 1/M². Real black holes emit more particle types as they heat up, which shifts the time fraction slightly. The 29.3% mass fraction does not move, since it only uses S ∝ M². For a mountain-mass black hole born in the Big Bang, the Page point fell about 4.9 billion years ago, so everything it emits today comes after the Page point.
- **P9 against "memory burden".** Dvali and coworkers propose that the information a black hole has stored slows its evaporation once about half of it is gone. If that is true, black holes far lighter than 1.7 × 10¹¹ kg survive today and the burst rate changes. This theory keeps the standard Hawking rate all the way down, so the two disagree: a confirmed memory-burden signal would rule out P9 as stated.

## The black-hole frequency comb

| # | Prediction | Reasoning | How to test |
|---|---|---|---|
| P14 | **Black holes ring at evenly spaced frequencies, like a comb, not a smooth hum.** The spacing is ħω = ln 2 · kT_Hawking, i.e. f = ln 2 · c³/(16π²GM). For a 60-solar-mass remnant like GW150914's, that is **about 15 Hz (Lean: between 14 and 16), inside LIGO's band** | A2: a horizon holds whole bits, so its area changes one bit (4 ln 2 · Għ/c³) at a time. One step costs ln 2 · kT_Hawking (Lean: `one_bit_energy_ln2`). The first version used one nat (4Għ/c³) by mistake, which gave 21 Hz; it is kept as superseded | Gravitational-wave spectroscopy of merger ringdowns and searches for late "echoes" (LIGO, Virgo, KAGRA, and future Einstein Telescope, Cosmic Explorer). A clean, smooth ringdown with no comb at the predicted spacing, at high signal-to-noise, would count against A2 |
| P15 | **Black holes give back their information.** Their radiation starts carrying it after 29.3% of the mass is gone, 64.6% of the way through their life (the Page time) | Finite bits (A2) and unitary evolution: the radiation's entanglement can only grow until half the bits have left, then it must fall | Not directly testable with astrophysical black holes; testable in analog black holes and in quantum simulations of evaporation |

## Correction: the first version of P1 was wrong

The first P1 said high-energy photons are slightly slower, from a regular grid of cells. That fails for two reasons:

- **Gamma-ray bursts:** Fermi (GRB 090510) and LHAASO (GRB 221009A) see no energy-dependent delay, pushing linear effects past the Planck scale.
- **Relativity:** a regular grid picks out a preferred frame. Lean proves it can't give every photon speed c (`regular_lattice_breaks_relativity`), and quantum corrections carry that violation down to low energies, where it is ruled out to extreme precision.

The fix: cells are sprinkled at **random** (Poisson), as in causal set theory. A random sprinkling has no preferred frame, so Lorentz symmetry holds exactly. The same randomness then predicts the size of dark energy (new P2). The old version stays in the code as a superseded regression test.

## What would kill the theory

- Any confirmed energy-dependent speed of light (P1).
- Dark energy measured as exactly constant (w = −1, no drift) to very high precision, or a Λ far from 1/√V (P2).
- Proton decay via p → e⁺π⁰ at Hyper-K rates expected for grand unification (P4).
- A charged Higgs boson (P5) or a fourth generation (P6).
- Faster-than-light signaling of any kind (P7, and the causality theorems).
- Neutrinos proven to be Dirac particles, e.g. by finding the right-handed partner directly (P3).

## Honest limits

- P2 predicts the size of Λ only to an order of magnitude, and the claim that a random sprinkling stays Lorentz invariant is a published theorem (Bombelli, Henson and Sorkin, 2009) cited here, not proved in Lean.
- P3–P6 come from the *minimality* part of A3. A theory that adds particles only when forced makes these predictions; that principle itself could be wrong.
- The theory still does not predict masses or coupling strengths, so it cannot yet predict, for example, the neutrinoless double-beta rate.
