module

public import Squeezing.GraphSpinSparseError

@[expose] public section

/-!
# The two angular thresholds for power-law exponents
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

variable {d : ℕ} {p q : ℝ}

/-- Critical value of the ratio p/d when testing the angular error against N^q. -/
def threshold (q : ℝ) := (3-Real.sqrt (3-2*q))/2

def nuSharp := (3-Real.sqrt (8/3))/2

def nuSmall := (3-Real.sqrt 2)/2

theorem threshold_sharp : threshold (1/6) = nuSharp := by
  rw [threshold,nuSharp,show (3:ℝ) - 2*(1/6) = 8/3 by norm_num]

theorem threshold_small : threshold (1/2) = nuSmall := by
  rw [threshold,nuSmall,show (3:ℝ) - 2*(1/2) = 2 by norm_num]

theorem threshold_lt_one (hq : q ≤ 1/2) : threshold q < 1 := by
  have hh := Real.sq_sqrt (by linarith only [hq] : 0 ≤ 3-2*q)
  have hs := Real.sqrt_nonneg (3-2*q)
  have hi : 1 < Real.sqrt (3-2*q) :=
    lt_of_pow_lt_pow_left₀ 2 hs (by linarith only [hh,hq])
  rw [threshold]
  linarith only [hi]

theorem threshold_range (hd : 0 < d) (hq : q ≤ 1/2) (h : p ≤ threshold q*d) : p < d :=
  h.trans_lt ((mul_lt_mul_of_pos_right (threshold_lt_one hq)
    (by exact_mod_cast hd : (0:ℝ)<d)).trans_eq (one_mul _))

theorem exponent_square (d : ℕ) (p : ℝ) :
    2*angularExponent d p = 3-(1+2*eta d p)^2 := by
  rw [angularExponent]
  ring

theorem exponent_lt_iff (hd : 0 < d) (hp : p < d) (hq : q ≤ 1/2) :
    angularExponent d p < q ↔ p < threshold q*d := by
  have hh := Real.sq_sqrt (by linarith only [hq] : 0 ≤ 3-2*q)
  have he := eta_pos hd hp
  rw [←div_lt_iff₀ (by exact_mod_cast hd : (0:ℝ)<d),threshold]
  have hs : Real.sqrt (3-2*q) < 1+2*eta d p ↔
      Real.sqrt (3-2*q)^2 < (1+2*eta d p)^2 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).symm
  have ha : p/d = 1-eta d p := by rw [eta]; ring
  rw [ha]
  constructor
  · intro h
    have hb := hs.mpr (by linarith only [hh,h,exponent_square d p])
    linarith only [hb]
  intro h
  have hb := hs.mp (by linarith only [h])
  linarith only [hh,hb,exponent_square d p]

theorem exponent_le_iff (hd : 0 < d) (hp : p < d) (hq : q ≤ 1/2) :
    angularExponent d p ≤ q ↔ p ≤ threshold q*d := by
  have hh := Real.sq_sqrt (by linarith only [hq] : 0 ≤ 3-2*q)
  have he := eta_pos hd hp
  rw [←div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d),threshold]
  have hs : Real.sqrt (3-2*q) ≤ 1+2*eta d p ↔
      Real.sqrt (3-2*q)^2 ≤ (1+2*eta d p)^2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).symm
  have ha : p/d = 1-eta d p := by rw [eta]; ring
  rw [ha]
  constructor
  · intro h
    have hb := hs.mpr (by linarith only [hh,h,exponent_square d p])
    linarith only [hb]
  intro h
  have hb := hs.mp (by linarith only [h])
  linarith only [hh,hb,exponent_square d p]

end Squeezing.GraphSpin.Sparse
