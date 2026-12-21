module

public import Mathlib

@[expose] public section

/-!
# New predictions: the black-hole frequency comb and the Page time
-/

namespace EmergentPhysics.New

open Real

/-- A Schwarzschild black hole's horizon area A(M) = 16πG²M²/c⁴ grows at
    rate dA/dM = 32πG²M/c⁴. -/
theorem area_rate (G c M : ℝ) :
    HasDerivAt (fun M => 16 * π * G ^ 2 * M ^ 2 / c ^ 4) (32 * π * G ^ 2 * M / c ^ 4) M := by
  have := ((hasDerivAt_pow 2 M).const_mul (16 * π * G ^ 2)).div_const (c ^ 4)
  convert this using 1; ring

/-- SUPERSEDED (kept as a regression test). This first version used
    ΔA = 4Għ/c³ as "one bit". That step is one nat of entropy (ΔS = k_B), not
    one bit (ΔS = k_B ln 2), so the comb spacing it gives is too wide by 1/ln 2.
    The corrected step is `one_bit_energy_ln2` below.

    P14 (old): the horizon gains or loses area ΔA = 4Għ/c³ at a time. The energy of one step, c²ΔA/(dA/dM), is exactly
    ħc³/(8πGM) = kT_Hawking. So black holes emit and ring at evenly spaced
    frequencies ω = n · c³/(8πGM), not a smooth spectrum. -/
theorem one_bit_energy (G c M ħ : ℝ) (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) :
    c ^ 2 * (4 * G * ħ / c ^ 3) / (32 * π * G ^ 2 * M / c ^ 4) = ħ * c ^ 3 / (8 * π * G * M) := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- P14 (size): for a 60-solar-mass remnant like GW150914's, the comb spacing
    f = c³/(16π²GM) lies between 20 and 23 Hz, inside LIGO's band. -/
theorem comb_in_ligo_band :
    (20 : ℝ) < (2998 * 10 ^ 5) ^ 3 / (16 * π ^ 2 * (6674 / 10 ^ 14) * (60 * 1989 * 10 ^ 27)) ∧
      (2998 * 10 ^ 5) ^ 3 / (16 * π ^ 2 * (6674 / 10 ^ 14) * (60 * 1989 * 10 ^ 27)) < (23 : ℝ) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hpos : 0 < 16 * π ^ 2 * (6674 / 10 ^ 14 : ℝ) * (60 * 1989 * 10 ^ 27) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- P15 (the Page time): with finite bits (A2) and unitary evolution, the
    radiation's entanglement peaks when half the bits have left. Bits ∝ M², so
    that is at M = M₀/√2, with 1 − 1/√2 ≈ 29.3% of the mass radiated. -/
theorem page_mass_fraction :
    (1 / sqrt 2) ^ 2 = 1 / 2 ∧ (29 : ℝ) / 100 < 1 - 1 / sqrt 2 ∧ 1 - 1 / sqrt 2 < (30 : ℝ) / 100 := by
  have hs : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hpos : 0 < sqrt 2 := by positivity
  have lo : (1414 : ℝ) / 1000 < sqrt 2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have hi : sqrt 2 < (1415 : ℝ) / 1000 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by rw [div_pow, hs]; norm_num, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hpos]; nlinarith
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hpos]; nlinarith

/-- P15 (when): the lifetime goes as M³, so what is left after the Page point
    is (1/√2)³ ≈ 35.4% of the lifetime. Information starts coming out
    64.6% of the way through. -/
theorem page_time_fraction :
    (64 : ℝ) / 100 < 1 - (1 / sqrt 2) ^ 3 ∧ 1 - (1 / sqrt 2) ^ 3 < (65 : ℝ) / 100 := by
  have hpos : 0 < sqrt 2 := by positivity
  have hs : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : (1 / sqrt 2) ^ 3 = sqrt 2 / 4 := by
    field_simp
    nlinarith
  have lo : (1414 : ℝ) / 1000 < sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hi : sqrt 2 < (1415 : ℝ) / 1000 := by rw [sqrt_lt' (by norm_num)]; norm_num
  rw [e]
  constructor <;> linarith

/-- P14 (corrected), N1 (Rules + physics). Inputs: Bekenstein-Mukhanov area
    quantization, H (each horizon cell holds one full bit), the Hawking
    spectrum, and ω = ΔM/ħ. Given H, the horizon changes one bit
    at a time, ΔS = k_B ln 2, i.e. ΔA = 4 ln 2 · Għ/c³. The energy of one step is
    ln 2 · ħc³/(8πGM) = ln 2 · kT_Hawking. This is Bekenstein–Mukhanov area
    quantization with the degeneracy g = 2 given H. -/
theorem one_bit_energy_ln2 (G c M ħ : ℝ) (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) :
    c ^ 2 * (4 * log 2 * G * ħ / c ^ 3) / (32 * π * G ^ 2 * M / c ^ 4) =
      log 2 * (ħ * c ^ 3 / (8 * π * G * M)) := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- P14 (corrected size): for a 60-solar-mass remnant the spacing
    f = ln 2 · c³/(16π²GM) lies between 14 and 16 Hz. -/
theorem comb_ln2_band :
    (14 : ℝ) < log 2 * ((2998 * 10 ^ 5) ^ 3 / (16 * π ^ 2 * (6674 / 10 ^ 14) * (60 * 1989 * 10 ^ 27))) ∧
      log 2 * ((2998 * 10 ^ 5) ^ 3 / (16 * π ^ 2 * (6674 / 10 ^ 14) * (60 * 1989 * 10 ^ 27))) < (16 : ℝ) := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  set f := (2998 * 10 ^ 5 : ℝ) ^ 3 / (16 * π ^ 2 * (6674 / 10 ^ 14) * (60 * 1989 * 10 ^ 27)) with hf
  have hpos : 0 < 16 * π ^ 2 * (6674 / 10 ^ 14 : ℝ) * (60 * 1989 * 10 ^ 27) := by positivity
  have flo : (2125 : ℝ) / 100 < f := by rw [hf, lt_div_iff₀ hpos]; nlinarith
  have fhi : f < (2165 : ℝ) / 100 := by rw [hf, div_lt_iff₀ hpos]; nlinarith
  constructor <;> nlinarith

/-- What only this theory fixes: Bekenstein–Mukhanov leave the degeneracy g
    free (spacing ln g · kT/ħ). Hod and loop-gravity proposals use g = 3. A2
    gives g = 2 given H (each horizon cell holds one full bit), so the two predictions differ by log 3 / log 2 ≈ 1.58, about
    15 Hz versus 23 to 24 Hz for a 60-solar-mass remnant. -/
theorem bits_vs_trits : log 2 < log 3 ∧ (3 : ℝ) / 2 < log 3 / log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log_lt_log (by norm_num) (by norm_num), ?_⟩
  rw [lt_div_iff₀ h2]
  have : (3 / 2) * log 2 = log (2 ^ (3 / 2 : ℝ)) := by
    rw [log_rpow (by norm_num)]
  rw [this]
  apply log_lt_log (by positivity)
  have : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one, sqrt_eq_rpow]
  rw [this]
  have : sqrt 2 < (1415 : ℝ) / 1000 := by rw [sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ## New predictions: consequences of g = 2

These follow from one fact the theory fixes and rivals leave open: each
horizon cell is a qubit, so a black hole's entropy is a whole number of bits,
S = n ln 2 (in units of k_B). With S = 4πGM²/(ħc) this gives a mass ladder. -/

/-- P8 (corrected): a horizon holds 4πGM²/(ħc ln 2) bits. At least one bit
    means M² ≥ ln 2 · ħc/(4πG). -/
theorem last_bit_ln2 (G ħ c M : ℝ) (hG : 0 < G) (hħ : 0 < ħ) (hc : 0 < c)
    (hN : 1 ≤ 4 * π * G * M ^ 2 / (ħ * c * log 2)) :
    log 2 * ħ * c / (4 * π * G) ≤ M ^ 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity)] at hN
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- N2 (Rules + physics; inputs: Bekenstein-Mukhanov area quantization, H),
    numeric check: the lightest black hole is √(ln 2/(4π)) of the Planck mass, between
    0.234 and 0.236 (about 5 micrograms). The old P8 said 0.141. -/
theorem lightest_black_hole :
    (234 / 1000 : ℝ) ^ 2 < log 2 / (4 * π) ∧ log 2 / (4 * π) < (236 / 1000 : ℝ) ^ 2 := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have hp : 0 < 4 * π := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- N3, the mass ladder (a one-line consequence of S ∝ M²): a black hole holding n bits has mass √n times the
    lightest one, so the allowed masses are M₁, √2 M₁, √3 M₁, … -/
theorem mass_ladder (M₁ M : ℝ) (n : ℕ) (h₁ : 0 < M₁) (hM : 0 ≤ M) (h : M ^ 2 = n * M₁ ^ 2) :
    M = sqrt n * M₁ := by
  rw [← sqrt_sq hM, h, sqrt_mul (Nat.cast_nonneg n), sqrt_sq h₁.le]

/-- N4, the line nearest the 2.821 kT Wien peak: lines sit at
    ħω = n · ln 2 · kT, and line n = 4 (2.77 kT) is closer to the thermal
    peak than every other line. This does not prove line 4 is the brightest:
    line strengths and greybody factors are not computed. Inputs: H, the
    Hawking spectrum, ω = ΔM/ħ. -/
theorem fourth_line_brightest (n : ℕ) (hn : n ≠ 4) :
    |4 * log 2 - 2821 / 1000| < |(n : ℝ) * log 2 - 2821 / 1000| := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  rw [abs_of_neg (by linarith)]
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · have : (n : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp h
    rw [abs_of_neg (by nlinarith)]; nlinarith
  · have : (5 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by nlinarith)]; nlinarith

/-- N2 from P8: in Planck units (G = ħ = c = 1), a black hole holding at
    least one bit has mass above 0.234 Planck masses. Uses `last_bit_ln2` and
    the numeric bound in `lightest_black_hole`. -/
theorem lightest_black_hole_from_last_bit (M : ℝ)
    (hN : 1 ≤ 4 * π * 1 * M ^ 2 / (1 * 1 * log 2)) : (234 / 1000 : ℝ) ^ 2 < M ^ 2 := by
  have h := last_bit_ln2 1 1 1 M one_pos one_pos one_pos hN
  have h2 := lightest_black_hole.1
  have : log 2 * 1 * 1 / (4 * π * 1) = log 2 / (4 * π) := by ring
  linarith

/-- Test N1b (GREEN): how wide are the comb lines? Take the Hawking power
P = ħc⁶/(15360πG²M²) (photons only, no greybody factor), the one-bit quantum
E = log 2·ħc³/(8πGM) and the line spacing f = E/h. The rate at which quanta
leave, P/E, divided by the spacing is π²/(120 (log 2)²), the same for every
mass. The natural line width is this rate over 2π, so smaller still. -/
theorem comb_width_ratio (ħ c G M : ℝ) (hħ : 0 < ħ) (hc : 0 < c) (hG : 0 < G) (hM : 0 < M) :
    let P := ħ * c ^ 6 / (15360 * π * G ^ 2 * M ^ 2)
    let E := log 2 * ħ * c ^ 3 / (8 * π * G * M)
    let f := E / (2 * π * ħ)
    (P / E) / f = π ^ 2 / (120 * (log 2) ^ 2) := by
  intro P E f
  have h2 : 0 < log 2 := log_pos (by norm_num)
  simp only [P, E, f]
  field_simp
  ring

/-- Test N1c (GREEN): that ratio is below 1/5, so the lines do not merge: the
comb is resolvable in principle, for black holes of any mass. Caveats: other
particle species raise the rate by a factor of a few, and greybody factors are
not included. -/
theorem comb_lines_resolved : π ^ 2 / (120 * (log 2) ^ 2) < 1 / 5 := by
  have hp := pi_lt_d2
  have hl := log_two_gt_d9
  have h0 : 0 < log 2 := log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

/-- Test N1d (GREEN): the comb with greybody factors and every species a heavy
black hole emits. Below the neutrino masses only photons and gravitons escape.
Page (1976, Phys. Rev. D 13, 198) gives about 17% and 2% of
2.011e-4 ħc⁶/(G²M²), so about 3.8e-5 ħc⁶/(G²M²) together, 1.84 times the bare
photon power of N1b. Using 4e-5 for margin, rate over spacing is below 1/2
(about 0.33). The Page coefficient is cited, not derived. -/
theorem comb_resolved_page :
    (4e-5 * 15360 * π) * (π ^ 2 / (120 * (log 2) ^ 2)) < 1 / 2 := by
  have hp := pi_lt_d2
  have hl := log_two_gt_d9
  have h0 : 0 < log 2 := log_pos (by norm_num)
  have hpos := pi_pos
  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_pos hpos hpos, sq_nonneg (log 2)]

/-- Test N2b (GREEN, a negative result): the lightest black hole (N2,
M² = log 2·ħc/(4πG)) is not a stable relic. Its last quantum carries the whole
mass M c², and at its own temperature kT = ħc³/(8πGM) the Boltzmann factor is
exp(−M c²/kT) = exp(−8πGM²/(ħc)) = 1/4, a mild suppression, not a barrier.
Greybody suppression (wavelength about 27 Planck lengths against a horizon of
0.47) lowers the rate by roughly 10⁻⁴, still leaving a lifetime near 10⁻³⁹ s,
and unitarity needs the last bit to leave. So this theory gives no relic dark
matter; making relics stable would be a fit, not a derivation. -/
theorem last_bit_boltzmann (G ħ c M : ℝ) (hG : 0 < G) (hħ : 0 < ħ) (hc : 0 < c)
    (hM : M ^ 2 = log 2 * ħ * c / (4 * π * G)) :
    exp (-(8 * π * G * M ^ 2 / (ħ * c))) = 1 / 4 := by
  have hp := pi_pos
  have : 8 * π * G * M ^ 2 / (ħ * c) = 2 * log 2 := by
    rw [hM]; field_simp; ring
  rw [this, show -(2 * log 2) = log ((2:ℝ)^2)⁻¹ by rw [log_inv, log_pow]; push_cast; ring,
    exp_log (by positivity)]
  norm_num

/-! ## Dark matter as an entropy effect (candidate, SUPERSEDED by D3)

Rules + physics, a candidate, not a derivation. Verlinde (2016,
arXiv:1611.02269) argues that in a de Sitter universe the entropy of the
horizon is displaced by matter, and below an acceleration a₀ = cH₀/(2π) gravity
becomes g = √(a₀ g_N) instead of g_N. This theory already uses an entropic step
for gravity and gets Λ, hence H₀, from cell fluctuations, so a₀ comes with no
new constant. Known problems, listed as falsifiers: galaxy clusters (the Bullet
Cluster) and the CMB peak heights are not explained by this alone. -/

/-- Test D1 (prediction, GREEN): for H₀ between 67 and 69 km/s/Mpc
    (2.17 to 2.24 × 10⁻¹⁸ s⁻¹), a₀ = cH₀/(2π) lies between 1.0 and
    1.2 × 10⁻¹⁰ m/s². The value fitted to galaxy rotation curves is about
    1.2 × 10⁻¹⁰ (McGaugh, Lelli and Schombert 2016), so the match is within
    about 15%. -/
theorem a0_from_hubble (H : ℝ) (h1 : 2.17e-18 ≤ H) (h2 : H ≤ 2.24e-18) :
    1.0e-10 < 299792458 * H / (2 * π) ∧ 299792458 * H / (2 * π) < 1.2e-10 := by
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have hp := pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Test D2 (GREEN): in the regime g = √(a₀ g_N), a star in a circular orbit
    around mass M has v⁴ = G M a₀ at every radius. Rotation curves go flat, and
    the flat speed is fixed by the visible mass alone: the baryonic
    Tully-Fisher relation, observed with small scatter. -/
theorem flat_rotation (G M a0 r v : ℝ) (hr : 0 < r) (hG : 0 < G) (hM : 0 < M) (ha : 0 < a0)
    (hcirc : v ^ 2 / r = Real.sqrt (a0 * (G * M / r ^ 2))) :
    v ^ 4 = G * M * a0 := by
  have hx : 0 ≤ a0 * (G * M / r ^ 2) := by positivity
  have h := congrArg (· ^ 2) hcirc
  simp only [Real.sq_sqrt hx] at h
  field_simp at h
  nlinarith [h]

/-- Test N2c (GREEN): the lattice deforms the uncertainty principle the other
    way from GUP. On cells of size ℓ, momentum is p = (2ħ/ℓ) sin(kℓ/2), so
    [x, p] = iħ cos(kℓ/2) = iħ √(1 − (pℓ/2ħ)²) ≤ iħ: uncertainty shrinks at high
    momentum, giving a maximum momentum. The GUP of Adler, Chen and Santiago
    needs [x, p] = iħ(1 + βp²) with β > 0, which is what stops Hawking emission
    and leaves a relic. The cells give β < 0, so the relic route is closed:
    checked, not assumed. Here x = kℓ/2.  SUPERSEDED (v25): this uses a regular-lattice cutoff, which picks a preferred frame and contradicts rule 1's random sprinkling. Relics stay ruled out by N2b alone. -/
theorem lattice_shrinks_uncertainty (x : ℝ) (h1 : -(π / 2) ≤ x) (h2 : x ≤ π / 2) :
    cos x = Real.sqrt (1 - sin x ^ 2) ∧ cos x ≤ 1 := by
  refine ⟨?_, cos_le_one x⟩
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨h1, h2⟩
  rw [← cos_sq', Real.sqrt_sq hc]

/-! ## Dark matter, revised: primordial black holes

D1 and D2 are SUPERSEDED as the dark matter account. They are correct algebra,
but entropic MOND-like gravity fails on galaxy clusters and the CMB peaks, and
no change to gravity alone can fix the CMB: the third peak needs pressureless
non-baryonic matter at recombination, and models that fit it (AeST, Skordis and
Zlosnik 2021) add new fields, which breaks minimality. Gravity goes back to the
standard limit of the entropic step.

Dark matter is now taken to be primordial black holes in the asteroid-mass
window, 10¹⁷ to 10²² g, still open in observations. They add no fields or
particles and act as cold dark matter for the CMB and clusters. What is not
predicted: their abundance, an initial condition. -/

/-- Test D3 (GREEN): a 10¹⁷ g (10¹⁴ kg) black hole lives longer than 10²⁵ s,
    using the photon-only lifetime 5120πG²M³/(ħc⁴), against a cosmic age of
    4.4 × 10¹⁷ s. So the light end of the window survives to today. -/
theorem pbh_survives :
    (10:ℝ) ^ 25 < 5120 * π * (6.674e-11) ^ 2 * (1e14) ^ 3 / (1.0546e-34 * 299792458 ^ 4) := by
  have hp := pi_gt_d2
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Test D4 (GREEN, a negative result): the cells alone make no primordial black
    holes. A 10¹⁷ g hole forms from a horizon region of about 7 × 10⁶⁵ cells,
    where Poisson fluctuations are δ = 1/√N ≈ 10⁻³³. Collapse needs δ ≈ 0.45, and
    Gaussian odds exp(−δ_c²/(2δ²)) = exp(−δ_c² N/2) have exponent at least 10⁶⁴.
    So the abundance in D3 needs an outside early-universe input, such as an
    inflation-like spectrum with large small-scale peaks, which the rules do not
    supply. -/
theorem pbh_from_cells_suppressed (N : ℝ) (hN : 10 ^ 65 ≤ N) :
    10 ^ 64 ≤ (0.45 : ℝ) ^ 2 * N / 2 := by nlinarith

/-- Test N1e (GREEN): three proposals for the area step, in Planck areas, all
    different. This theory: 4 log 2 ≈ 2.77 (one bit). Hod (1998), from the
    high-overtone limit of the real part of the quasinormal frequencies,
    ω_R → T_H log 3: 4 log 3 ≈ 4.39. Maggiore (2008), from the even spacing of
    the damping rates: 8π ≈ 25.1. So absorption-line spacing tells them apart.
    The comb is in the black hole's response (absorption lines, Foit and Kleban
    2019; Agullo, Cardoso and others 2021), not in the classical quasinormal
    tones, whose pitches are not evenly spaced. -/
theorem area_steps_distinct : 4 * log 2 < 4 * log 3 ∧ 4 * log 3 < 8 * π := by
  have h3 : log 3 < 2 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 3) (by norm_num); linarith
  constructor
  · have := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3); linarith
  · nlinarith [pi_gt_d2]

/-- Test N1f (GREEN): greybody factors without Page's numerics, at high frequency.
    A light ray around a black hole of mass M (G = c = 1) with turning radius r
    has impact parameter b² = r³/(r − 2M). Its minimum over r > 2M is 27M²,
    since r³ − 27M²(r − 2M) = (r − 3M)²(r + 6M). Rays with smaller b fall in, so
    the capture cross-section is 27πM². -/
theorem photon_sphere_min (M r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    27 * M ^ 2 ≤ r ^ 3 / (r - 2 * M) := by
  have hpos : 0 < r - 2 * M := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [sq_nonneg (r - 3 * M), mul_pos hM hpos]

/-- Test N1g (GREEN): the minimum is reached at the photon sphere r = 3M. -/
theorem photon_sphere_attained (M : ℝ) (hM : 0 < M) :
    (3 * M) ^ 3 / (3 * M - 2 * M) = 27 * M ^ 2 := by
  have : M ≠ 0 := hM.ne'
  field_simp; ring

/-- Test N1h (GREEN): the capture area 27πM² is 27/16 of the horizon area 16πM²,
    so geometric optics raises the photon power of N1b by 27/16: about
    3.5 × 10⁻⁵ ħc⁶/(G²M²), within a few percent of Page's 3.4 × 10⁻⁵. The comb's
    rate over spacing becomes below 0.3, derived rather than cited. Gravitons, a
    further tenth or so, still use Page's number (N1d). -/
theorem geometric_optics_width : (27 / 16 : ℝ) * (π ^ 2 / (120 * (log 2) ^ 2)) < 0.3 := by
  have hp := pi_lt_d2
  have hl := log_two_gt_d9
  have h0 : 0 < log 2 := log_pos (by norm_num)
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

/-- Test N1i (GREEN): the comb without any of Page's numbers. In geometric
    optics every massless field with two polarizations is captured over the same
    27πM², so gravitons at most match photons; at low frequency spin 2 is
    suppressed more, so this overestimates them (Page finds about a tenth of the
    photon power). Photons plus gravitons at the geometric-optics value give rate
    over spacing below 0.6, so the comb lines stay apart. The high-frequency
    cross-section oscillates a few percent around 27πM², well inside the margin. -/
theorem comb_resolved_without_page :
    2 * ((27 / 16 : ℝ) * (π ^ 2 / (120 * (log 2) ^ 2))) < 0.6 := by
  have hp := pi_lt_d2
  have hl := log_two_gt_d9
  have h0 : 0 < log 2 := log_pos (by norm_num)
  rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

end EmergentPhysics.New
