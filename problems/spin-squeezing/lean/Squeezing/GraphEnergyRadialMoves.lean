module

public import Squeezing.GraphEnergyRadialFields

@[expose] public section

/-!
# Moving a uniform spin past local fields
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField WeightedTorque
variable {P : Mat N} {u v : ℝ} {A B : Single} {w : Space N}

theorem site_contract (ha : Axis A) (i : Fin N) (w : Space N) :
    ‖site A i w‖ ≤ ‖w‖ := by
  refine ((site A i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact (ha.site_norm i).trans (by norm_num)

theorem field_norm (h : Regular P 0) (ha : Axis A) (i : Fin N) :
    ‖row A (P i)‖ ≤ 1 := by
  rw [row]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ j, P i j) (Finset.sum_le_sum fun j _ => ?_)
    (h.rows i).le)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg le_rfl _ _)]
  exact mul_le_of_le_one_right (h.nonneg le_rfl _ _) ((ha.site_norm j).trans (by norm_num))

theorem mean_as_row (A : Single) (i : Fin N) :
    row A (uniform N i) = spinMean N A := by
  simp only [row,uniform_apply,spinMean,spin_total,Finset.smul_sum]

theorem centered_row (P : Mat N) (A : Single) (i : Fin N) :
    row A ((P-uniform N) i) = row A (P i) - spinMean N A := by
  rw [←mean_as_row A i]
  simp only [row,Matrix.sub_apply,Complex.ofReal_add,Complex.ofReal_neg,sub_eq_add_neg,scale_add,scale_neg,
    Finset.sum_add_distrib,Finset.sum_neg_distrib]

theorem same_mean (P : Mat N) (A : Single) (i : Fin N) :
    Commute (row A (P i)) (spinMean N A) := by
  rw [←mean_as_row A i]
  apply sub_eq_zero.mp
  simp only [row_commutator,sub_self,Sharp.op_scale_zero,Finset.sum_const_zero]

theorem ad_mean (h : Regular P 0) (ha : Axis A) (hb : Axis B) (i : Fin N) :
    ‖ad (row B (P i)) (spinMean N A)‖ ≤ (N:ℝ)⁻¹ := by
  obtain ⟨C,z,hc,hz,he⟩ := spin_site N ha hb
  have hr : ad (halfSpin N A) (row B (P i)) = z • row C (P i) := by
    simp only [row,map_sum,map_smul,he,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [ad_left,spinMean,ad_scale_left,hr,norm_neg,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_smul]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (field_norm h hc i))

theorem uniform_pass (hn : 0 < N) (ha : Axis A) (w : Space N) :
    ‖spinMean N A w‖ ≤ ‖w‖ :=
  ((spinMean N A).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (mean_norm hn ha))

theorem parallel_pass (hn : 0 < N) (ha : Axis A) (P : Mat N) (i : Fin N) (w : Space N) :
    ‖row A (P i) (spinMean N A w)‖ ≤ ‖row A (P i) w‖ := by
  rw [←mul_apply_eq_comp,(same_mean P A i).eq,mul_apply_eq_comp]
  exact uniform_pass hn ha _

theorem axial_pass (h : Regular P 0) (hn : 0 < N) (ha : Axis A) (i : Fin N) (hw : ‖w‖=1) :
    ‖row Z (P i) (spinMean N A w)‖ ≤ ‖row Z (P i) w‖ + (N:ℝ)⁻¹ := by
  have he := (ad (row Z (P i)) (spinMean N A)).le_opNorm w
  rw [hw,mul_one] at he
  have hh := he.trans (ad_mean h ha z_axis i)
  rw [ad_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp] at hh
  have hb := norm_sub_le (row Z (P i) (spinMean N A w) - spinMean N A (row Z (P i) w))
    (-(spinMean N A (row Z (P i) w)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hb
  linarith only [hb,hh,uniform_pass hn ha (row Z (P i) w)]

theorem field_square_pass (h : Regular P 0) (hn : 0 < N) (ha : A = X ∨ A = Y)
    (i : Fin N) (hw : ‖w‖=1) :
    ‖row A ((P-uniform N) i) (spinMean N A w)‖ + ‖row Z (P i) (spinMean N A w)‖ ≤
      fluct P w i + (N:ℝ)⁻¹ := by
  have hA : Axis A := ha.imp_right Or.inl
  linarith only [parallel_pass hn hA (P-uniform N) i w,axial_pass h hn hA i hw,
    fluct_planar ha P w i]


end Squeezing.GraphEnergy.Radial
