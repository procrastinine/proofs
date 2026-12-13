module

public import Squeezing.TiltedSpinMoments
public import Squeezing.VelocityMeanSpin
public import Squeezing.GraphEnergyMeanEntropy

@[expose] public section

/-!
# An exact balance identity for the tilted Gibbs preparation

A ladder operator for the direction of the selecting field intertwines
the Gibbs weight with a scalar multiple of itself. Taking real traces
gives the identity used for the transverse moments.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry Velocity TowerIdentity
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

theorem negate (σ U : Op N) : mean σ (-U) = -mean σ U := by
  rw [mean,mul_neg σ U,GraphEnergy.MeanField.trace_negative,Complex.neg_re,mean]

theorem swap (d : Density σ) (hu : star U = U) (hv : star V = V) :
    mean σ (U*V) = mean σ (V*U) := by
  rw [←Ward.mean_star d.positive (U*V),star_mul U V,hu,hv]

theorem skew (d : Density σ) (hu : star U = U) (hv : star V = V) :
    mean σ (I • (U*V)) = -mean σ (I • (V*U)) := by
  rw [←Ward.mean_star d.positive (I • (U*V)),star_smul I (U*V),star_mul U V,hu,hv,
    Complex.star_def,Complex.conj_I,GraphEnergy.scale_neg,negate]

theorem commute_initial (hk : Rotational K) (β J m : ℝ) :
    Commute (initial K β J m) (jx N) := by
  have hx : Commute (jx N) (selected K J m) :=
    hk.x.symm.sub_right (HybridQuench.commute_scalar (Commute.refl _) _).symm
  have he := (AuxiliaryBlock.exp_intertwines (AuxiliaryBlock.scalar hx (-(β:ℂ)))).symm
  rw [initial,Pointer.base,Ward.root_sq (selected_symmetric hk J m)]
  exact HybridQuench.commute_scalar he _

theorem shift_selected (hk : Rotational K) (hT : Commute K T)
    (hc : T * jx N - jx N * T = T) (β J m : ℝ) :
    T * initial K β J m =
      (Real.exp (2*(β*J/2*m)):ℂ) • (initial K β J m * T) := by
  have he : T * selected K J m - selected K J m * T = (-((J*m:ℝ):ℂ)) • T := by
    rw [selected,mul_sub,sub_mul,mul_scalar,scalar_mul,hT.eq,sub_eq_iff_eq_add.mp hc,
      smul_add]
    module
  have ht := AuxiliaryBlock.shifted he (-(β:ℂ))
  rw [show -(β:ℂ)*(-((J*m:ℝ):ℂ)) = ((2*(β*J/2*m):ℝ):ℂ) by push_cast; ring,
    ←Complex.ofReal_exp,expo] at ht
  rw [initial,Pointer.base,Ward.root_sq (selected_symmetric hk J m),
    mul_scalar,scalar_mul,ht,smul_smul,smul_smul,mul_comm]

theorem shift_trace (hk : Rotational K) (hT : Commute K T)
    (hc : T * jx N - jx N * T = T) (β J m : ℝ) (U : Op N) :
    mean (initial K β J m) (U*T) =
      Real.exp (2*(β*J/2*m)) * mean (initial K β J m) (T*U) := by
  rw [mean,←mul_assoc,cyclic _ T,←mul_assoc,shift_selected hk hT hc,scalar_mul,mul_assoc,
    trace_smul,Complex.re_ofReal_mul,mean]

theorem balance_scalar {h x y : ℝ} (he : x-y = Real.exp (2*h)*(x+y)) :
    y = -Real.tanh h * x := by
  rw [two_mul,Real.exp_add] at he
  rw [Real.tanh_eq,Real.exp_neg]
  have hp := Real.exp_pos h
  field_simp
  linarith only [he]

theorem balance (hk : Rotational K) (hu : star U = U) (hv : star V = V)
    (hT : Commute K (U+I • V))
    (hc : (U+I • V) * jx N - jx N * (U+I • V) = U+I • V)
    (β J m : ℝ) (ht : star T = T) :
    mean (initial K β J m) (I • (V*T)) =
      -Real.tanh (β*J/2*m)*mean (initial K β J m) (U*T) := by
  have d := initial_density hk β J m
  have hh := shift_trace hk hT hc β J m T
  rw [mul_add,add_mul,mul_scalar,scalar_mul,mean_add,mean_add,swap d ht hu,skew d ht hv,
    ←sub_eq_add_neg] at hh
  exact balance_scalar hh

end Squeezing.TiltedSpin
