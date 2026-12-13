module

public import Kpz.Profile.WavePainleveSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Local certificates for the second Painlevé equation

The physical coordinate is s = (c+t)/4, with |t| ≤ 1. Each integer
polynomial is divided by the same positive scale. Multiplication of
the equation by four times the cube of that scale clears all denominators.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace Kpz.Profile.Painleve

def localTime (c : ℤ) (s : ℝ) := 4*s-(c:ℝ)
def value (c : ℤ) (p : List ℤ) (s : ℝ) : ℝ :=
  aeval (localTime c s) (ofCoeffList p) / unitScale
def slope (c : ℤ) (p : List ℤ) (s : ℝ) : ℝ :=
  4 * aeval (localTime c s) (derivative (ofCoeffList p)) / unitScale
def accel (c : ℤ) (p : List ℤ) (s : ℝ) : ℝ :=
  16 * aeval (localTime c s) (derivative (derivative (ofCoeffList p))) / unitScale

lemma pos_unit : (0:ℝ) < unitScale := by norm_num [unitScale,scale]

lemma hasDerivAt_value (c : ℤ) (p : List ℤ) (s : ℝ) :
    HasDerivAt (value c p) (slope c p s) s := by
  have ht : HasDerivAt (localTime c) 4 s := by
    unfold localTime
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (4:ℝ)).sub_const (c:ℝ)
  have h := ((ofCoeffList p).hasDerivAt_aeval (localTime c s)).comp s ht
  rw [slope,mul_comm (4:ℝ)]
  exact h.div_const _

lemma hasDerivAt_slope (c : ℤ) (p : List ℤ) (s : ℝ) :
    HasDerivAt (slope c p) (accel c p s) s := by
  have ht : HasDerivAt (localTime c) 4 s := by
    unfold localTime
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (4:ℝ)).sub_const (c:ℝ)
  have h := ((derivative (ofCoeffList p)).hasDerivAt_aeval (localTime c s)).comp s ht
  have he (a : ℝ) : 16*a = 4*(a*4) := by ring
  rw [accel,he]
  exact (h.const_mul 4).div_const _

def errorPoly (c : ℤ) (p : List ℤ) : ℤ[X] :=
  let Y := ofCoeffList p
  (C 64 * derivative (derivative Y) - (C c + X)*Y) * C (unitScale^2) -
    C 8 * Y * Y * Y

lemma residual_represents (c : ℤ) (p : List ℤ) :
    Code.Represents bits (residual c p) (errorPoly c p) := by
  unfold residual errorPoly
  have h := Code.represents bits p
  exact (((Code.represents_const _ _).mul (Code.represents_second _ _) |>.sub
    (((Code.represents_const _ _).add (Code.represents_indet _)).mul h)).mul
    (Code.represents_const _ _)).sub ((((Code.represents_const _ _).mul h).mul h).mul h)

lemma residual_eval (c : ℤ) (p : List ℤ) (s : ℝ) :
    aeval (localTime c s) (errorPoly c p) =
      (accel c p s - s*value c p s - 2*value c p s^3)*(4*(unitScale:ℝ)^3) := by
  simp only [errorPoly,accel,value,map_sub,map_mul,map_add,aeval_C,aeval_X,localTime,
    algebraMap_int_eq,Int.coe_castRingHom,Int.cast_pow,Int.cast_ofNat]
  have h := pos_unit
  field_simp
  ring

set_option exponentiation.threshold 1000 in
lemma equation {c : ℤ} {u : Seed} {r : Jet} {s : ℝ}
    (hs : |localTime c s| ≤ 1) (hok : checkEquation c u r = true) :
    let p := u.coefficients c r
    |accel c p s - s*value c p s - 2*value c p s^3| ≤ 1/10^74 := by
  simp only [checkEquation,Bool.and_eq_true,decide_eq_true_eq] at hok
  let p := u.coefficients c r
  obtain ⟨⟨_,_,hscale⟩,hb⟩ := hok
  have hu := (residual_represents c p).uniform hb hs
  have hp : 0 < 4*(unitScale:ℝ)^3 := by have := pos_unit; positivity
  rw [residual_eval,abs_mul,abs_of_pos hp] at hu
  apply (mul_le_mul_iff_left₀ hp).mp
  refine hu.trans ?_
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hscale

end Kpz.Profile.Painleve
