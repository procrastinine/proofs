module

public import Squeezing.WeightedTorqueLocal

@[expose] public section

/-!
# First derivatives of local spins and fields

The torque of a mixed pair of spin components is a sum of bounded
on-site matrices times fields and a diagonal correction. This gives
simultaneously an operator norm at each site and a sum of squares
estimate over all sites.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

open Sharp (bilinear)

structure Derivative (W : Mat N) (T : Op N) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  norm : ‖T‖ ≤ a*N
  site_norm : ∀ ⦃C : Single⦄, Axis C → ∀ i : Fin N, ‖ad T (site C i)‖ ≤ a
  site_bound : ∀ ⦃C : Single⦄, Axis C → ArrayBound W (fun i => ad T (site C i)) a

theorem bilinear_rows (A B : Single) (W : Mat N) :
    bilinear A B W = ∑ i, site A i * row B (W i) := by
  simp only [bilinear,row,mul_sum,GibbsSymmetry.mul_scalar]

theorem bilinear_bound (h : Profile W) (ha : Axis A) (hb : Axis B) :
    Derivative W (bilinear A B W) 3 := by
  refine ⟨by norm_num,?_,fun C hc i => ?_,fun C hc => ?_⟩
  · rw [bilinear_rows]
    refine (norm_sum_le _ _).trans (le_trans (b:=∑ _i : Fin N, (3:ℝ)) (sum_le_sum fun i _ => ?_) ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_mul (ha.site_norm i) (h.row_norm hb i)
        (norm_nonneg _) (by norm_num)).trans (by norm_num))
    simp [mul_comm]
  · rw [ad_bilinear_site h.symm]
    refine (norm_add_le _ _).trans ?_
    refine le_trans (b:=1+1+1) (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) (by norm_num)
    · exact (norm_mul_le _ _).trans ((mul_le_mul (bracket_norm ha hc i)
        (h.row_norm hb i) (norm_nonneg _) zero_le_one).trans (by norm_num))
    · exact (norm_mul_le _ _).trans ((mul_le_mul (bracket_norm hb hc i)
        (h.row_norm ha i) (norm_nonneg _) zero_le_one).trans (by norm_num))
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (h.diag_abs i) (remainder_norm ha hb hc i)
      (norm_nonneg _) zero_le_one).trans (by norm_num)
  · simp_rw [ad_bilinear_site h.symm]
    exact ((((field_array W hb).left zero_le_one (bracket_norm ha hc)).add
      ((field_array W ha).left zero_le_one (bracket_norm hb hc))).add
      (diag_array h zero_le_one (remainder_norm ha hb hc))).mono (by norm_num)

namespace Derivative

theorem add {U : Op N} (h : Derivative W T a) (j : Derivative W U b) :
    Derivative W (T+U) (a+b) := by
  refine ⟨add_nonneg h.nonneg j.nonneg,?_,fun C hc i => ?_,fun C hc => ?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.norm j.norm)
  · rw [ad_add_left]
    exact (norm_add_le _ _).trans (add_le_add (h.site_norm hc i) (j.site_norm hc i))
  simp_rw [ad_add_left]
  exact (h.site_bound hc).add (j.site_bound hc)

theorem scale (h : Derivative W T a) (z : ℂ) : Derivative W (z • T) (‖z‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nonneg,?_,fun C hc i => ?_,fun C hc => ?_⟩
  · rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.norm (norm_nonneg _)
  · rw [ad_scale_left,norm_smul]
    exact mul_le_mul_of_nonneg_left (h.site_norm hc i) (norm_nonneg _)
  simp_rw [ad_scale_left]
  exact (h.site_bound hc).scale z

theorem row_bound (h : Derivative W T a) (hw : Profile W) (hc : Axis C) :
    ArrayBound W (fun i => ad T (row C (W i))) (2*a) := by
  simp_rw [ad_row]
  exact (h.site_bound hc).mix hw

theorem field_estimate (h : Derivative W T a) (hw : Profile W) (v : Space N) :
    (∑ i, ‖comm T (fields W i) v‖^2) ≤ (4*a)^2 * expval (D W) v := by
  rw [expval_D hw.symm,Fintype.sum_prod_type,Fin.sum_univ_three]
  change (∑ i, ‖ad T (row X (W i)) v‖^2) + (∑ i, ‖ad T (row Y (W i)) v‖^2) +
    (∑ i, ‖ad T (row Z (W i)) v‖^2) ≤ (4*a)^2 * fieldForm W v
  linarith only [(h.row_bound hw x_axis).estimate v,(h.row_bound hw y_axis).estimate v,
    (h.row_bound hw z_axis).estimate v,mul_nonneg (sq_nonneg a) (form_nonneg W v)]

end Derivative

theorem cross_bound (h : Profile W) (ha : Axis A) (hb : Axis B) (r : ℝ) :
    Derivative W ((r:ℂ) • Sharp.cross A B W) (3*|r|) := by
  have hh := (((bilinear_bound h ha hb).add (bilinear_bound h hb ha)).scale
    ((1/2:ℝ):ℂ)).scale (r:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),show |r| * (1/2*(3+3))=3*|r| by ring] at hh
  exact hh

end Squeezing.WeightedTorque
