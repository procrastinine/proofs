module

public import Squeezing.ChargeLimitDephase

@[expose] public section

/-!
# Transfer of a transverse readout to a partly polarized spin product
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open DiffuseSpin (product_density detector detector_sq detector_pos detector_plane)
variable {a c y r w : ℝ}

theorem from_sign_magnetization (σ : Op N) (p : ℝ) :
    magnetization (dephase p σ) = p * magnetization σ := by
  simp only [magnetization,jx,mean_sum,(x_row _).mean,←Finset.mul_sum,mul_left_comm p]

theorem from_sign_cross (σ : Op N) (p : ℝ) :
    cross (dephase p σ) = p * cross σ := by
  have he : jy N = ∑ i, siteY (N:=N) i := rfl
  simp only [cross,he,mean_add,Finset.sum_mul,Finset.mul_sum,mean_sum,
    (y_row _).right.mean,(y_row _).left.mean]
  simp only [←Finset.mul_sum,←mul_add,mul_left_comm p]

theorem from_sign_y (h : Centered σ) (p : ℝ) :
    secondY (dephase p σ) = 1 - p^2 + p^2 * secondY σ := by
  have he : jy N = ∑ i, siteY (N:=N) i := rfl
  have hm (i j : Fin N) : mean (dephase p σ) (siteY i*siteY j) =
      (if i = j then (1-p^2)/4 else 0) + p^2 * mean σ (siteY i*siteY j) := by
    by_cases hj : i=j
    · subst j
      have ht : basisTrace (dephase p σ) = 1 := by
        simp only [basisTrace,←element_apply,dephase_element]
        simp only [multiplier,ite_true,Finset.prod_const_one,one_mul]
        simpa only [basisTrace,←element_apply] using h.trace
      rw [ite_eq_left rfl,y_sq,mean_scale,mean_scale,mean_one h.trace,mean_one ht]
      ring
    rw [ite_eq_right hj,zero_add]
    exact (y_row i).pair (y_row j) hj σ p
  simp only [secondY,he,sq (∑ i, siteY i),Finset.sum_mul,Finset.mul_sum,mean_sum,hm]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn := h.size
  field_simp

theorem from_sign_readout (h : Centered σ) (h' : Centered (dephase p σ)) (b : ℝ) :
    detector (dephase p σ) 1 (-(p*b)) ^ 2 = 1-p^2 + p^2 * detector σ 1 (-b)^2 := by
  rw [detector_sq h.positive,detector_sq h'.positive,transverse_normalized,transverse_normalized,
    secondZ_eq h.size h.axial,secondZ_eq h'.size h'.axial,from_sign_y h,from_sign_cross]
  ring

end Squeezing.ChargeLimit
