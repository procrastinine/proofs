import Kpz.ThermalTransport.Weighted

/-!
# Volume-independent bounds at the ends of an interval

A one-site partial trace and a two-site commutator both have bounded
norm in the centered Gibbs space. The constants depend on the bond
and the inverse temperature alone.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.ThermalState Finset
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Weighted

variable {d n : ℕ} [NeZero d] (η : Bond d) (β : ℝ)

def siteCost : ℝ := 2 * (d:ℝ) * localityFactor η (β/2)

theorem siteCost_nonneg : 0 ≤ siteCost η β := by
  unfold siteCost
  have := localityFactor_pos η (β/2)
  positivity

variable (i : Fin (n+1)) (A : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ)

theorem site_bound :
    ‖rep (η.HZ 0 (n+1)) β ((siteMU i).ptr A)‖ ≤
      siteCost η β * ‖rep (η.HZ 0 (n+1)) β A‖ := by
  have hl := localityFactor_pos η (β/2)
  let H := η.HZ 0 (n+1)
  have he (a b : Fin d) :
      ‖rep H β (loc i (eu a b) * A * loc i (eu b a))‖ ≤
        2 * localityFactor η (β/2) * ‖rep H β A‖ := by
    refine (right H β _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · exact (norm_imaginary_loc η i (β/2) (eu b a)).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl.le (norm_eu_le _ _)) (by norm_num))
    · exact (left H β _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le a b)))
  rw [MU.ptr,Fintype.card_fin,map_smul,norm_smul,norm_inv,Complex.norm_natCast]
  simp only [siteMU_E,map_sum]
  calc
    _ ≤ (d:ℝ)⁻¹ * ∑ _a : Fin d, ∑ _b : Fin d, 2 * localityFactor η (β/2) * ‖rep H β A‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ =>
        norm_sum_le_of_le _ fun b _ => he a b) (by positivity)
    _ = _ := by
      rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,siteCost]
      unfold H
      field_simp

theorem covariance_ptr :
    (covariance (η.HZ 0 (n+1)) ((siteMU i).ptr A) ((siteMU i).ptr A) β).re ≤
      siteCost η β ^ 2 * (covariance (η.HZ 0 (n+1)) A A β).re := by
  refine covariance_bound _ _ _ _ (η.HZ_conjTranspose _ _)
    (z := gibbs (η.HZ 0 (n+1)) β A) ?_
  have h := site_bound η β i (centered (η.HZ 0 (n+1)) β A)
  rw [ThermalState.centered,(siteMU i).ptr_sub,(siteMU i).ptr_smul,
    (siteMU i).ptr_of_comm (siteMU i).comm_one] at h
  exact h

def letterCost (a : Lt d) := 2 * (‖fL a‖ * localityFactor η (β/2))

theorem letterCost_nonneg (a : Lt d) : 0 ≤ letterCost η β a := by
  have := localityFactor_pos η (β/2)
  unfold letterCost
  positivity

def rightCost : ℝ := ∑ v : Fin 2 → Lt d, ‖cf v η.h‖ *
    (letterCost η β (v 1) * letterCost η β (v 0))

theorem rightCost_nonneg : 0 ≤ rightCost η β :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
    (mul_nonneg (letterCost_nonneg _ _ _) (letterCost_nonneg _ _ _))

def bondCost : ℝ := ‖η.h‖ + rightCost η β

theorem bondCost_nonneg : 0 ≤ bondCost η β :=
  add_nonneg (norm_nonneg _) (rightCost_nonneg _ _)

theorem letter (v : Lt d) :
    ‖rep (η.HZ 0 (n+1)) β (A * loc i (fL v))‖ ≤
      letterCost η β v * ‖rep (η.HZ 0 (n+1)) β A‖ :=
  (right _ _ _ _).trans (mul_le_mul_of_nonneg_right
    (norm_imaginary_loc η i _ _) (norm_nonneg _))

theorem bond_right (b X : ℤ) :
    ‖rep (η.HZ 0 (n+1)) β (A * η.bondF b (n+1) X)‖ ≤
      rightCost η β * ‖rep (η.HZ 0 (n+1)) β A‖ := by
  rw [Bond.bondF]
  split_ifs with h
  · rw [complete_two η.h,map_sum,Finset.mul_sum,map_sum,rightCost,Finset.sum_mul]
    refine norm_sum_le_of_le _ fun v _ => ?_
    rw [map_smul,Matrix.mul_smul,map_smul,norm_smul,padL_tp2 (by omega),← Matrix.mul_assoc,
      mul_assoc ‖cf v η.h‖, mul_assoc (letterCost η β (v 1))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (letter η β ⟨(X-b).toNat+1,by omega⟩ _ (v 1)).trans (mul_le_mul_of_nonneg_left
      (letter η β ⟨(X-b).toNat,by omega⟩ A (v 0)) (letterCost_nonneg η β (v 1)))
  · rw [Matrix.mul_zero,map_zero,norm_zero]
    exact mul_nonneg (rightCost_nonneg _ _) (norm_nonneg _)

theorem bond_bound (b X : ℤ) :
    ‖rep (η.HZ 0 (n+1)) β (η.bondF b (n+1) X * A - A * η.bondF b (n+1) X)‖ ≤
      bondCost η β * ‖rep (η.HZ 0 (n+1)) β A‖ := by
  rw [map_sub,bondCost,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((left _ _ _ _).trans (mul_le_mul_of_nonneg_right (norm_bond η _ _ _) (norm_nonneg _)))
    (bond_right η β A b X))

theorem covariance_bond (b X : ℤ) :
    (covariance (η.HZ 0 (n+1)) (η.bondF b (n+1) X * A - A * η.bondF b (n+1) X)
      (η.bondF b (n+1) X * A - A * η.bondF b (n+1) X) β).re ≤
      bondCost η β ^ 2 * (covariance (η.HZ 0 (n+1)) A A β).re := by
  refine covariance_bound _ _ _ _ (η.HZ_conjTranspose _ _) (z := 0) ?_
  have h := bond_bound η β (centered (η.HZ 0 (n+1)) β A) b X
  rw [ThermalState.centered,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,sub_sub_sub_cancel_right] at h
  rw [zero_smul,sub_zero]
  exact h

end Kpz.ThermalTransport.Weighted
