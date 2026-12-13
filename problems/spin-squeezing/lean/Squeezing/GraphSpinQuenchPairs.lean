module

public import Squeezing.GraphSpinQuenchWords

@[expose] public section

/-!
# An exact transverse signal curvature from pair creation
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

open Radius (ket_up)
open Exchange HybridProduct

theorem pair_words (hd : ∀ i, D i i = 0) :
    component Y D (plusX N) =
      ∑ i, ∑ j, (-(D i j:ℂ)/4) • ket (double i j) := by
  simp only [component,sum_apply,smul_apply,mul_apply_eq_comp]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i=j
  · subst j
    simp [hd]
  rw [double_y hij]
  module

theorem pair_zero (hd : ∀ i, D i i = 0) :
    ⟪plusX N,component Y D (plusX N)⟫_ℂ = 0 := by
  rw [pair_words hd,←ket_up]
  simp only [inner_sum,inner_smul_right,ket_inner]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hij : i=j
  · subst j
    simp [hd]
  rw [ite_eq_right (double_ne hij),mul_zero]

theorem pair_read (hs : D.IsSymm) (hd : ∀ i, D i i = 0) (hij : i ≠ j) :
    ⟪ket (double i j),component Y D (plusX N)⟫_ℂ = -(D i j:ℂ)/2 := by
  have he (k l : Fin N) :
      (-(D k l:ℂ)/4) * (if double i j = double k l then 1 else 0) =
        (if k=i then (if l=j then -(D i j:ℂ)/4 else 0) else 0) +
        (if k=j then (if l=i then -(D j i:ℂ)/4 else 0) else 0) := by
    simp only [double_iff hij]
    split_ifs <;> grind
  rw [pair_words hd]
  simp only [inner_sum,inner_smul_right,ket_inner,he,sum_add_distrib]
  rw [sum_comm,sum_comm (f:=fun k l => if k=j then
    (if l=i then -(D j i:ℂ)/4 else 0) else 0)]
  simp [hs.apply i j]
  ring

theorem pair_norm (hs : D.IsSymm) (hd : ∀ i, D i i = 0) :
    ⟪component Y D (plusX N),component Y D (plusX N)⟫_ℂ = (frob D:ℂ)/8 := by
  rw [congrArg (fun v => ⟪v,component Y D (plusX N)⟫_ℂ) (pair_words hd)]
  simp only [sum_inner,inner_smul_left,frob,Complex.ofReal_sum,Complex.ofReal_pow,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i=j
  · subst j
    simp [hd]
  rw [pair_read hs hd hij]
  simp only [map_div₀,map_neg,map_ofNat,Complex.conj_ofReal]
  ring

theorem aligned (T : Mat N) :
    component X T (plusX N) = ((∑ i, (degree T i:ℂ))/4) • plusX N := by
  change bilinear X X T (plusX N) = _
  rw [←row_sum,sum_apply,sum_div,sum_smul]
  exact sum_congr rfl fun i _ => by rw [mul_apply_eq_comp,row_x,map_smul,x_up]; module

theorem opposite (hd : ∀ i, D i i = 0) :
    component Z D (plusX N) = -component Y D (plusX N) := by
  simp only [component,sum_apply,smul_apply,mul_apply_eq_comp,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i=j
  · subst j
    simp [hd]
  rw [z_up j,map_smul,off_up Z hij,z_up,map_smul,smul_smul I I,Complex.I_mul_I,
    neg_one_smul,smul_neg,off_apply Y Y (Ne.symm hij)]

namespace Bonds
variable (h : Bonds T U)
include h

theorem generated :
    pair T U (plusX N) =
      (-((∑ i, (degree T i:ℂ)))/8) • plusX N +
        (-(1/2):ℂ) • component Y (T-U) (plusX N) := by
  rw [pair,Angle.Signed.interaction,V,sub_apply,zero_apply,smul_apply,add_apply,add_apply,
    aligned,opposite h.noZ,show component Y (T-U) = component Y T - component Y U from
      difference _ _ _ _,sub_apply]
  push_cast
  module

theorem slope_x_norm :
    ‖flow T U (jx N) (plusX N)‖^2 = frob (T-U)/8 := by
  rw [h.slope_x,norm_smul,norm_neg,Complex.norm_I,one_mul,norm_sq_eq_re_inner (𝕜:=ℂ),
    pair_norm h.symm h.hollow,RCLike.re_to_complex,Complex.div_ofNat_re,Complex.ofReal_re]

theorem loss :
    expval (flow T U (flow T U (jx N))) (plusX N) = -frob (T-U)/8 := by
  have hF : (flow T U (jx N)).toLinearMap.IsSymmetric :=
    torque_symmetric (pair_symmetric T U) (FieldGround.x_symmetric N)
  have he : ⟪pair T U (plusX N),flow T U (jx N) (plusX N)⟫_ℂ =
      I*(frob (T-U):ℂ)/16 := by
    rw [h.slope_x,h.generated,inner_add_left,inner_smul_left,inner_smul_left,
      inner_smul_right,inner_smul_right,pair_zero h.hollow,pair_norm h.symm h.hollow]
    simp only [map_neg,map_div₀,map_one,map_ofNat]
    ring
  have hs {A : Op N} (ha : A.toLinearMap.IsSymmetric) (u v : Space N) :
      ⟪u,A v⟫_ℂ = ⟪A u,v⟫_ℂ := (ha u v).symm
  rw [expval,flow_eq,ad_eq,smul_apply,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    inner_smul_right,inner_sub_right,hs (pair_symmetric T U),hs hF (plusX N),he,
    ←inner_conj_symm,he]
  simp only [map_div₀,map_mul,Complex.conj_I,map_ofNat,Complex.conj_ofReal]
  rw [show I*(I*(frob (T-U):ℂ)/16- -I*(frob (T-U):ℂ)/16) = -(frob (T-U):ℂ)/8 by
    linear_combination ((frob (T-U):ℂ)/8) * Complex.I_mul_I]
  simp

end Bonds

end Squeezing.GraphSpin.Quench
