module

public import Squeezing.ProductEnergyTorque
public import Squeezing.GraphEnergyMeanPinch
public import Squeezing.WardPreparedMean

@[expose] public section

/-!
# Weighted comparison with a variational pressure bound
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


theorem likelihood (h : 0 < x) (s b : ℝ) :
    x * (s - (Real.log x + b)) ≤ Real.exp (-b) * Real.exp s := by
  have he := Real.add_one_le_exp (s - (Real.log x + b))
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans he) h.le).trans_eq ?_
  conv_lhs => lhs;rw [←Real.exp_log h]
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem scalar_transfer {ι : Type*} [Fintype ι] (h : 0 < x) (e f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (b : ℝ) :
    x * ((∑ i, e i * f i) - (Real.log x + b)*(∑ i, f i)) ≤
      Real.exp (-b) * ∑ i, Real.exp (e i) * f i := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [←sub_mul,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (likelihood h _ _) (hf _)

theorem expval_pull (ha : A.toLinearMap.IsSymmetric) (G : Op N) (v : Space N) :
    expval (A*G*A) v = expval G (A v) := by
  rw [expval,mul_apply_eq_comp,mul_apply_eq_comp]
  change (⟪v,A (G (A v))⟫_ℂ).re = _
  rw [←show ⟪A v,G (A v)⟫_ℂ = ⟪v,A (G (A v))⟫_ℂ from ha _ _]
  rfl

theorem expval_shift (ha : A.toLinearMap.IsSymmetric) (v : Space N)
    (h : L v = (x:ℂ) • v) (b : ℝ) :
    expval (A^2 * (L + (b:ℂ) • (1:Op N))) v = (x+b)*‖A v‖^2 := by
  rw [expval,mul_apply_eq_comp,add_apply,smul_apply,one_apply_eq_self,h,←add_smul,map_smul,
    inner_smul_right,←Complex.ofReal_add,Complex.re_ofReal_mul,sq,mul_apply_eq_comp]
  change (x+b) * (⟪v,A (A v)⟫_ℂ).re = _
  rw [←show ⟪A v,A v⟫_ℂ = ⟪v,A (A v)⟫_ℂ from ha _ _,norm_square]

theorem switch (a : Frame σ L) (ha : A.toLinearMap.IsSymmetric)
    (v : Space N) :
    ∑ i, ‖⟪v,A (a.basis i)⟫_ℂ‖^2 = ‖A v‖^2 := by
  have h (i : a.ι) : ⟪v,A (a.basis i)⟫_ℂ = ⟪A v,a.basis i⟫_ℂ := (ha _ _).symm
  simp_rw [h]
  exact a.basis.sum_sq_norm_inner_left (A v)


theorem test (a : Frame σ L) (ha : A.toLinearMap.IsSymmetric)
    (hg : G.toLinearMap.IsSymmetric) (hc : Capped G C) (b : ℝ) :
    mean σ (A*G*A) - mean σ (A^2*(L+(b:ℂ) • (1:Op N))) ≤
      Real.exp (C-b) * ‖A‖^2 := by
  obtain ⟨v,e,hv⟩ := eigenbasis G hg
  have he : ∑ j, Real.exp (e j) ≤ Real.exp C := by
    have hh := hc.trace hg v
    simpa only [level_expval _ _ _ (v.norm_eq_one _) (hv _)] using hh
  rw [a.diagonal,a.diagonal,←Finset.sum_sub_distrib]
  let f (i : a.ι) (j : Fin (2^N)) := ‖⟪v j,A (a.basis i)⟫_ℂ‖^2
  have h (i) : a.p i * expval (A*G*A) (a.basis i) -
      a.p i * expval (A^2*(L+(b:ℂ) • (1:Op N))) (a.basis i) ≤
      Real.exp (-b) * ∑ j, Real.exp (e j) * f i j := by
    rw [←mul_sub,expval_pull ha,expval_shift ha _ (a.log_eigen i),diagonal_form G v e hv,
      ←v.sum_sq_norm_inner_right (A (a.basis i))]
    exact scalar_transfer (a.pos i) e (f i) (fun _ => sq_nonneg _) b
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [←Finset.mul_sum,Finset.sum_comm,Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,
    mul_comm (Real.exp C),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg ‖A‖))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←Finset.mul_sum,show ∑ i, f i j = ‖A (v j)‖^2 from switch a ha _]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using A.le_opNorm (v j)) 2

end Squeezing.WeightedTorque
