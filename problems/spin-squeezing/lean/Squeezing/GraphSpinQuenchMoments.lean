module

public import Squeezing.GraphSpinQuenchPairs
public import Squeezing.GraphSpinQuenchTriple
public import Squeezing.GraphCostPure

@[expose] public section

/-!
# Initial covariance derivatives for the full pair Hamiltonian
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

open Mixed MixedNoise GraphCost

theorem as_row_y (N : ℕ) : jy N = row Y (fun _ => 1) := by
  rw [jy,y_halfSpin,spin_total]
  simp only [row,Complex.ofReal_one,one_smul]

theorem as_row_z (N : ℕ) : jz N = row Z (fun _ => 1) := by
  rw [z_halfSpin,spin_total]
  simp only [row,Complex.ofReal_one,one_smul]

theorem row_turn (u : Fin N → ℝ) :
    row Z u (plusX N) = I • row Y u (plusX N) := by
  simp only [row,sum_apply,smul_apply,z_up,smul_sum]
  exact sum_congr rfl fun _ _ => by module

theorem row_inner_y (u v : Fin N → ℝ) :
    ⟪row Y u (plusX N),row Y v (plusX N)⟫_ℂ = ((∑ i, u i*v i:ℝ):ℂ)/4 := by
  rw [←row_inner_z,row_turn,row_turn,inner_smul_left,inner_smul_right,Complex.conj_I,
    ←mul_assoc,neg_mul I I,Complex.I_mul_I,neg_neg,one_mul]

theorem curvature_sum (hs : T.IsSymm) (D : Mat N) :
    ∑ i, curvature T D i = -frob D := by
  simp only [curvature,sum_sub_distrib,rowSq,frob]
  rw [sum_comm]
  have he (j : Fin N) : ∑ i, T i j * degree D j = degree T j * degree D j := by
    rw [←sum_mul,degree]
    congr 1
    exact sum_congr rfl fun i _ => hs.apply j i
  simp only [he,sub_self,zero_sub]

theorem pair_form {A : Op N} (h : A.toLinearMap.IsSymmetric) (B : Op N) :
    expval (A*B) (plusX N) = (⟪A (plusX N),B (plusX N)⟫_ℂ).re :=
  congrArg Complex.re (h _ _).symm

theorem pair_reverse {A : Op N} (h : A.toLinearMap.IsSymmetric) (B : Op N) :
    expval (A*B) (plusX N) = (⟪B (plusX N),A (plusX N)⟫_ℂ).re := by
  rw [pair_form h,←inner_conj_symm,Complex.conj_re]

theorem first_y_symm (T U : Mat N) :
    (flow T U (jy N)).toLinearMap.IsSymmetric :=
  torque_symmetric (pair_symmetric T U) (conjugate_symmetric N)

theorem second_y_symm (T U : Mat N) :
    (flow T U (flow T U (jy N))).toLinearMap.IsSymmetric :=
  torque_symmetric (pair_symmetric T U) (first_y_symm T U)

theorem exp_add (A B : Op N) :
    expval (A+B) (plusX N) = expval A (plusX N) + expval B (plusX N) := by
  rw [expval,expval,expval,add_apply,inner_add_right,Complex.add_re]

namespace Bonds
variable (h : Bonds T U)
include h

theorem y_y' :
    (⟪jy N (plusX N),flow T U (jy N) (plusX N)⟫_ℂ).re = 0 := by
  rw [h.slope_y,as_row_y,row_turn,inner_smul_right,inner_smul_right,row_inner_y]
  simp

theorem z_y' :
    (⟪jz N (plusX N),flow T U (jy N) (plusX N)⟫_ℂ).re =
      (∑ i, degree (T-U) i)/8 := by
  rw [h.slope_y,as_row_z,inner_smul_right,row_inner_z]
  simp only [one_mul]
  rw [show (1/2:ℂ)*(((∑ i, degree (T-U) i:ℝ):ℂ)/4) =
      ((∑ i, degree (T-U) i:ℝ):ℂ)/8 by ring,Complex.div_ofNat_re,Complex.ofReal_re]

theorem z_y'' :
    (⟪jz N (plusX N),flow T U (flow T U (jy N)) (plusX N)⟫_ℂ).re = 0 := by
  rw [h.acceleration,as_row_z,row_turn,inner_smul_left,inner_add_right,orthogonal,
    inner_smul_right,row_inner_y]
  simp

theorem y_y'' :
    (⟪jy N (plusX N),flow T U (flow T U (jy N)) (plusX N)⟫_ℂ).re =
      -frob (T-U)/16 := by
  rw [h.acceleration,as_row_y,inner_add_right,orthogonal,add_zero,inner_smul_right,row_inner_y]
  simp only [one_mul,curvature_sum h.planar,Complex.ofReal_neg]
  rw [show (1/4:ℂ)*(-(frob (T-U):ℂ)/4) = -(frob (T-U):ℂ)/16 by ring]
  simp

theorem y'_norm :
    ‖flow T U (jy N) (plusX N)‖^2 = (∑ i, (degree (T-U) i)^2)/16 := by
  rw [h.slope_y,norm_smul,mul_pow,row_norm_z]
  norm_num
  ring

theorem initial_x :
    expval (flow T U (jx N)) (plusX N) = 0 := by
  rw [expval,h.slope_x,inner_smul_right,pair_zero h.hollow,mul_zero,Complex.zero_re]

theorem initial_cross :
    expval (flow T U (jy N*jz N + jz N*jy N)) (plusX N) =
      (∑ i, degree (T-U) i)/4 := by
  rw [map_add,flow_mul,flow_mul,collective_z,zero_mul,mul_zero,zero_add,add_zero,exp_add,
    pair_reverse (first_y_symm T U),pair_form (axial_symmetric _),h.z_y']
  ring

theorem twice_cross :
    expval (flow T U (flow T U (jy N*jz N + jz N*jy N))) (plusX N) = 0 := by
  simp only [map_add,flow_mul,collective_z,zero_mul,mul_zero,zero_add,add_zero,
    exp_add,pair_reverse (second_y_symm T U),pair_form (axial_symmetric _),h.z_y'']

theorem initial_variance :
    expval (flow T U ((jy N)^2)) (plusX N) = 0 := by
  rw [sq,flow_mul,exp_add,pair_reverse (first_y_symm T U),
    pair_form (conjugate_symmetric _),h.y_y',add_zero]

theorem twice_variance :
    expval (flow T U (flow T U ((jy N)^2))) (plusX N) =
      ((∑ i, (degree (T-U) i)^2) - frob (T-U))/8 := by
  have he : expval (flow T U (jy N)*flow T U (jy N)) (plusX N) =
      (∑ i, (degree (T-U) i)^2)/16 := by
    rw [pair_form (first_y_symm T U),←h.y'_norm,norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  rw [sq,second_product,exp_add,exp_add,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    CollectiveTraces.expval_rsmul,he,pair_reverse (second_y_symm T U),
    pair_form (conjugate_symmetric _),h.y_y'']
  ring

end Bonds

end Squeezing.GraphSpin.Quench
