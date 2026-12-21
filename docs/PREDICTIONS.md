# Predictions

This page has two parts. The first lists results the theory reproduces: they follow from its rules, but other theories predicted them first, so they are tests the theory must pass rather than new predictions. The second lists new predictions: numbers the theory fixes where existing theories leave a free choice or choose differently.

Lean checks are in [`EmergentPhysics/Predictions/`](../EmergentPhysics/Predictions/).

## New predictions

All four are Rules + physics. Inputs: Bekenstein-Mukhanov area quantization, full horizon cells (derived in test 116 from rule 2 and the second law: one bit per 4 ln 2 Planck areas), the Hawking spectrum, and ω = ΔM/ħ. So a black hole's entropy is a whole number of bits, S = n ln 2. Bekenstein and Mukhanov (1995) proposed that horizon area comes in steps, with a degeneracy g they left free. Hod and some loop-gravity work use g = 3. This theory gives g = 2.

| # | Prediction | Lean | Rival value | Test |
|---|---|---|---|---|
| N1 | A black hole absorbs and emits only at evenly spaced transition frequencies, f = ln 2 · c³/(16π²GM). This is a comb of absorption lines in its response, not the classical quasinormal tones, whose pitches are not evenly spaced. For a 60-solar-mass remnant the spacing is 14 to 16 Hz | `one_bit_energy_ln2`, `comb_ln2_band` | Hod's g = 3 (from quasinormal ω_R → T ln 3) gives 23 to 24 Hz (`bits_vs_trits`); Maggiore's area step 8π is about 9 times wider (N1e); classical general relativity gives no comb | Absorption lines in ringdown and echo searches (Foit and Kleban 2019; Agullo, Cardoso and others 2021) (LIGO, Virgo, KAGRA, Einstein Telescope, Cosmic Explorer) |
| N2 | The lightest possible black hole is √(ln 2/4π) ≈ 0.235 Planck masses, about 5 micrograms | `last_bit_ln2`, `lightest_black_hole`, `lightest_black_hole_from_last_bit` | g = 3 gives 0.296; no quantization gives no minimum | The final burst of an evaporating black hole |
| N3 | Black-hole masses come in a ladder M₁, √2 M₁, √3 M₁, … | `mass_ladder` | Same ladder with a different M₁ for g = 3 | Not directly testable; it is the source of N1 |
| N4 | Among Hawking emission lines at ħω = n · ln 2 · kT, the fourth is nearest the 2.821 kT Wien peak (brightness not proved) | `fourth_line_brightest` | For g = 3, lines sit at n · 1.10 kT and the third is nearest the peak | Spectrum of a black hole's final seconds |

Caveats. N4 uses the bare thermal peak (2.821 kT) and ignores greybody factors, which reshape the spectrum. The lines in N1 are narrow enough to resolve: emission rate over spacing is about 0.17 for every mass (N1b, N1c), about 0.3 for photons with greybody factors derived from the photon sphere (N1f to N1h), and about 0.33 with Page's graviton share added (N1d). Bekenstein's own favorite was g = 2, so the value is not unheard of; what is new is that it follows here from rule 2 and the second law (test 116) rather than being chosen freely.

Two earlier versions were wrong. The first comb used one nat of entropy per step (4Għ/c³) instead of one bit, which gave 21 Hz. The first lightest-black-hole result used the horizon area in Planck units instead of its bit count, which gave 0.141 Planck masses. Both are kept in the code as superseded.

## What the theory reproduces

These follow from the rules, the cell algebra A4, and the second law, as marked in the README. Each was predicted earlier by the source listed, so passing them shows consistency, not discovery.

| Result | Why it follows here | Predicted earlier by | Status (Dec 2026) |
|---|---|---|---|
| Light speed is the same at every energy | Cells are scattered at random, so there is no preferred frame (C2, proved only in 1+1D for Poisson count statistics) | Special relativity; causal sets (Bombelli, Lee, Meyer, Sorkin 1987) | Consistent: LHAASO's GRB 221009A rules out linear effects to 10× the Planck energy |
| Dark energy is Λ ~ 1/√V ≈ 10⁻¹²² in Planck units, drifting slowly, and always comparable to matter | Cell numbers fluctuate by √N, and V ~ t⁴ gives Λ ~ 1/t² | Sorkin, "everpresent Λ" (1990s) | Within a factor of 3 (P2b) of the measured 2.9 × 10⁻¹²². DESI hints of a drifting w fit |
| Neutrinos are their own antiparticles (Majorana) | Minimality (A3) adds no right-handed neutrino, so mass comes from the Weinberg operator. Tests 65 and 104 only say that if one were added it would need Y = 0 | Weinberg (1979) | Neutrinoless double-beta decay not yet seen |
| No proton decay through new gauge bosons, no charged Higgs, no fourth generation | Minimality: no grand unification, one Higgs doublet, three generations | The Standard Model | Fourth generation excluded (LEP: 2.98 ± 0.01 light neutrinos); the others not seen |
| Gravity is no faster than light | Causality holds for every field on the cells (test 3b) | General relativity | Confirmed by GW170817 to 1 part in 10¹⁵ |
| Black holes born with about 1.7 × 10¹¹ kg are exploding now | Their Hawking lifetime equals the age of the universe | Hawking (1974) | No explosion confirmed; KM3NeT's 220 PeV neutrino has been proposed as one |
| A 1 m device stores at most about 10⁷⁰ bits; the observable universe at most about 10¹²³ | Information scales with surface area | Bekenstein (1981); 't Hooft, Susskind; Bousso (1999) | Limits, not measurements |
| One kilogram computes at most about 5 × 10⁵⁰ operations per second | Quantum speed limit for energy mc² | Margolus and Levitin (1998); Lloyd (2000) | A limit |
| Radiation carries information out after 29.3% of the mass is gone, 64.6% through the lifetime | Finite bits and unitary evolution | Page (1993) | Testable only in analog systems |

The rules force all of these together, while rivals each disagree with at least one: grand unified theories predict proton decay and extra Higgs bosons, regular-lattice gravity predicts energy-dependent light speed, a fixed cosmological constant predicts no drift, and Dirac-only neutrinos predict no neutrinoless double-beta decay.

## Caveats

- Classical ringing is not the comb. Quasinormal pitches approach a constant at high overtones and only the damping rates are evenly spaced; quasinormal modes also miss part of the response, which the full Green's function captures (Arnaudo, Carballo and Withers, arXiv:2510.18956). N1 is a statement about absorption lines in that response.

- The 64.6% assumes a fixed number of particle types. A hot black hole emits more types, which shifts it slightly. The 29.3% does not change.
- The exploding-black-hole result assumes the standard Hawking rate to the end, which the theory does not derive. If "memory burden" (Dvali and coworkers) is real, the black holes ending today are much lighter, hotter and dimmer, and the result fails.
- Λ is predicted only to within a factor of 3 (P2b, using the Hubble volume). Lean proves Lorentz invariance of Poisson count statistics only in 1+1D (C2); the general result (Bombelli, Henson and Sorkin 2009) is cited, not proved in Lean. The per-step cell update does not need an external clock: the step is the reading of an internal Page-Wootters clock, and causality holds relative to it (test 120). Still open: showing that different choices of clock subsystem give consistent slicings.
- The neutrino, proton, Higgs and generation results depend on minimality. If nature adds particles that are not forced, they fail.
- The theory does not predict masses or couplings, so it gives no rates.
- Dark matter: primordial black holes of 10¹⁷ to 10²² g are allowed with no new fields and survive to today (D3), but the cells' own fluctuations make none (D4): their abundance needs an outside early-universe input. An earlier candidate, entropic MOND-like gravity (D1, D2), is superseded: it fails on clusters and the CMB. One-bit relics were checked and rejected (N2b; N2c superseded). Sterile keV neutrino dark matter is strongly constrained by X-ray and Lyman-alpha data, and minimality adds no sterile neutrino anyway.

## What would rule the theory out

- Any energy dependence of the speed of light in gamma-ray timing (LHAASO, CTA, Fermi). Random sprinkling keeps every frame equivalent, so the theory allows none at any order. Testable now; shared with causal set theory.

- Dark matter: closing the asteroid-mass window for primordial black holes (microlensing, femtolensing, or Hawking-radiation limits), or detecting a dark matter particle.

- No absorption comb near the N1 spacing in a high signal-to-noise ringdown or echo search, but only if the lines are narrower than their spacing: Γ < Δf, i.e. Q > f/Δf. The line width is now computed (N1b, N1c): the emission rate divided by the spacing is π²/(120 ln² 2) ≈ 0.17 for every mass, so the lines stay separate (about 0.33 once Page's greybody factors for photons and gravitons are included, N1d).
- Any confirmed energy dependence of the speed of light.
- Dark energy: |w + 1| < 0.05 is consistent. DESI-style w0wa evidence, at more than 5σ, for a drift larger than the fluctuation size, or Λ far from 1/√V, would rule it out.
- Proton decay at grand-unification rates, a charged Higgs, or a fourth generation.
- Faster-than-light signaling of any kind.
- Neutrinos shown to be Dirac particles.
- Frequent nearby black-hole explosions, as dark-charge models predict.

## The first light-speed result was wrong

The first version said high-energy photons travel slightly slower, because the cells formed a regular grid. Gamma-ray bursts (Fermi GRB 090510, LHAASO GRB 221009A) show no such delay, and Lean proves a regular grid cannot give every photon speed c (`regular_lattice_breaks_relativity`). The cells are now scattered at random, which is also what produces the dark-energy result. The grid version is kept as superseded.
