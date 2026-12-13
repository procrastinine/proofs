module

public import Squeezing.ProductEnergyCollectiveQuench
public import Squeezing.GraphEnergyTorque

@[expose] public section

/-!
# Products of spin fluctuations

The quadratic operator F is the sum of the squares of X−Nm, Y and Q.
Its commutator with each of these operators is either zero or a scalar
multiple of one of the others. We exploit this closure without assuming
that the state factors over sites.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry Velocity GraphCost TowerIdentity
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

open GraphEnergy (ad ad_eq ad_mul)

inductive Letter (m : ℝ) : Op N → Prop where
  | x : Letter m (deviationX N (2*m))
  | y : Letter m (jy N)
  | z : Letter m (jz N)

inductive Word (m : ℝ) : ℕ → Op N → Prop where
  | unit : Word m 0 1
  | cons {k : ℕ} {D W : Op N} : Letter m D → Word m k W → Word m (k+1) (D*W)

theorem Letter.word (h : Letter m T) : Word m 1 T := by
  simpa only [mul_one] using Word.cons h Word.unit

theorem Word.append (h : Word m k U) (j : Word m l V) : Word m (k+l) (U*V) := by
  induction h with
  | unit => simpa only [zero_add,one_mul]
  | @cons k D U hd hu ih =>
    rw [mul_assoc,show k+1+l = k+l+1 by omega]
    exact Word.cons hd ih

theorem Letter.pow (h : Letter m T) (k : ℕ) : Word m k (T^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Word.unit
  | succ k ih => rw [pow_succ']; exact Word.cons h ih

theorem Letter.dominated (h : Letter m T) (v : Space N) :
    ‖T v‖^2 ≤ expval (fluctuationOp N m) v := by
  rw [fluctuationOp,QuarticThermal.form_add,QuarticThermal.form_add,sq (deviationX _ _),
    sq (jy N),sq (jz N),
    GraphEnergy.square_form (starD N m),GraphEnergy.square_form (starY N),
    GraphEnergy.square_form (starZ N)]
  cases h <;> linarith only [sq_nonneg ‖deviationX N (2*m) v‖,sq_nonneg ‖jy N v‖,
    sq_nonneg ‖jz N v‖]

theorem fluctuation_ad (hc : Commute (casimir N) U) (m : ℝ) :
    ad (fluctuationOp N m) U = (-((2*N*m:ℝ):ℂ)) • (ad (jx N) U) := by
  rw [fluctuation_eq,ad_eq,add_mul,mul_add,sub_mul,mul_sub,scalar_mul,mul_scalar,
    scalar_mul,mul_scalar,one_mul,mul_one,hc.eq,ad_eq]
  module

theorem Letter.replace (h : Letter m T) (hm : 0 ≤ m) :
    ∃ (V : Op N) (z : ℂ), Letter m V ∧ ‖z‖ ≤ 2*N*m ∧ ad (fluctuationOp N m) T = z • V := by
  obtain ⟨hx,hy,hz⟩ := GraphEnergy.spin_invariant N
  have hxy : ad (jx N) (jy N) = I • jz N := (spin_algebra N).1
  have hxz : ad (jx N) (jz N) = -(I • jy N) := by
    rw [ad_eq,←neg_sub]
    exact congrArg Neg.neg (spin_algebra N).2.2
  cases h with
  | x =>
    refine ⟨jy N,0,Letter.y,by rw [norm_zero]; positivity,?_⟩
    have he (A : Op N) : ad A (1:Op N) = 0 := by rw [ad_eq,mul_one,one_mul,sub_self]
    have hzero (a : ℂ) : a • (0 : Op N) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp
    rw [deviationX,map_sub,map_smul,he,fluctuation_ad hx,ad_eq,sub_self,
      hzero,hzero,sub_zero,zero_smul ℂ (jy N)]
  | y =>
    refine ⟨jz N,-((2*N*m:ℝ):ℂ)*I,Letter.z,?_,?_⟩
    · rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
        abs_of_nonneg (by positivity)]
    rw [fluctuation_ad hy,hxy,smul_smul]
  | z =>
    refine ⟨jy N,((2*N*m:ℝ):ℂ)*I,Letter.y,?_,?_⟩
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
        abs_of_nonneg (by positivity)]
    rw [fluctuation_ad hz,hxz,smul_neg,GraphEnergy.scale_neg,neg_neg,smul_smul]

end Squeezing.TiltedSpin
