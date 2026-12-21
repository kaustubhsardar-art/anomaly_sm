/-!
# Gauge anomaly cancellation for one Standard Model generation

All fermions are written as left-handed Weyl fields. Hypercharges use the
convention Q = T₃ + Y and are scaled by 6 so every value is an integer.
-/

namespace EmergentPhysics

/-- One left-handed Weyl multiplet. -/
structure Field where
  name  : String
  color : Int   -- SU(3) dimension (1 or 3)
  weak  : Int   -- SU(2) dimension (1 or 2)
  cubic : Int   -- SU(3) cubic anomaly index: +1 triplet, -1 antitriplet, 0 singlet
  y6    : Int   -- 6 × hypercharge
deriving Repr

def Q  : Field := ⟨"Q_L", 3, 2,  1,  1⟩   -- Y =  1/6
def uc : Field := ⟨"u^c", 3, 1, -1, -4⟩   -- Y = -2/3
def dc : Field := ⟨"d^c", 3, 1, -1,  2⟩   -- Y =  1/3
def L  : Field := ⟨"L",   1, 2,  0, -3⟩   -- Y = -1/2
def ec : Field := ⟨"e^c", 1, 1,  0,  6⟩   -- Y =  1

def generation : List Field := [Q, uc, dc, L, ec]

def sumBy (f : Field → Int) (fs : List Field) : Int :=
  (fs.map f).foldl (· + ·) 0

/-- [U(1)_Y]³: Σ multiplicity · Y³ -/
def u1Cubed (fs : List Field) : Int :=
  sumBy (fun f => f.color * f.weak * f.y6 ^ 3) fs

/-- gravity²·U(1)_Y: Σ multiplicity · Y -/
def gravU1 (fs : List Field) : Int :=
  sumBy (fun f => f.color * f.weak * f.y6) fs

/-- [SU(3)]²·U(1)_Y: colored fields only -/
def su3sqU1 (fs : List Field) : Int :=
  sumBy (fun f => if f.color = 3 then f.weak * f.y6 else 0) fs

/-- [SU(2)]²·U(1)_Y: doublets only -/
def su2sqU1 (fs : List Field) : Int :=
  sumBy (fun f => if f.weak = 2 then f.color * f.y6 else 0) fs

/-- [SU(3)]³: triplets minus antitriplets -/
def su3Cubed (fs : List Field) : Int :=
  sumBy (fun f => f.weak * f.cubic) fs

/-- Witten global SU(2) anomaly: number of doublets -/
def doublets (fs : List Field) : Int :=
  sumBy (fun f => if f.weak = 2 then f.color else 0) fs

theorem u1_cubed_cancels   : u1Cubed  generation = 0 := by decide
theorem grav_u1_cancels    : gravU1   generation = 0 := by decide
theorem su3sq_u1_cancels   : su3sqU1  generation = 0 := by decide
theorem su2sq_u1_cancels   : su2sqU1  generation = 0 := by decide
theorem su3_cubed_cancels  : su3Cubed generation = 0 := by decide
theorem witten_even        : doublets generation % 2 = 0 := by decide

/-- All perturbative and global gauge anomalies cancel for one generation. -/
theorem sm_generation_anomaly_free :
    u1Cubed generation = 0 ∧ gravU1 generation = 0 ∧
    su3sqU1 generation = 0 ∧ su2sqU1 generation = 0 ∧
    su3Cubed generation = 0 ∧ doublets generation % 2 = 0 :=
  ⟨u1_cubed_cancels, grav_u1_cancels, su3sq_u1_cancels,
   su2sq_u1_cancels, su3_cubed_cancels, witten_even⟩

/-- Sanity check: drop the electron singlet and the theory becomes anomalous. -/
theorem no_electron_anomalous : u1Cubed [Q, uc, dc, L] ≠ 0 := by decide

/-- Rule 3 v6: a generation is minimal. Removing any one field breaks at
    least one anomaly condition, so no smaller set of these fields works. -/
def anomalous (fs : List Field) : Bool :=
  u1Cubed fs != 0 || gravU1 fs != 0 || su3sqU1 fs != 0 || su2sqU1 fs != 0 ||
    su3Cubed fs != 0 || doublets fs % 2 != 0

theorem generation_minimal :
    anomalous [uc, dc, L, ec] ∧ anomalous [Q, dc, L, ec] ∧ anomalous [Q, uc, L, ec] ∧
    anomalous [Q, uc, dc, ec] ∧ anomalous [Q, uc, dc, L] := by decide

end EmergentPhysics
