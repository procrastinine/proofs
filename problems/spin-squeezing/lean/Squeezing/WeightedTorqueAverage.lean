module

public import Squeezing.WeightedTorqueNonuniform

@[expose] public section

/-!
# Uniform spin averages preserve the field estimate

A collective spin rotates each field to a field in another direction
with the same spatial weights. After division by the number of sites,
multiplication by this spin is bounded in the field quadratic form.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

open Complex (I)

theorem spin_site (N : ℕ) (ha : Axis A) (hb : Axis B) : ∃ (C : Single) (z : ℂ), Axis C ∧
    ‖z‖ ≤ 1 ∧ ∀ i : Fin N, ad (halfSpin N A) (site B i) = z • site C i := by
  rcases ha with rfl|rfl|rfl
  · rw [←x_halfSpin]
    rcases hb with rfl|rfl|rfl
    · refine ⟨X,0,x_axis,by simp,fun i => ?_⟩
      rw [zero_smul ℂ (site X i)]
      exact (site_relations i).xx
    · exact ⟨Z,I,z_axis,by simp,fun i => (site_relations i).xy⟩
    exact ⟨Y,-I,y_axis,by simp,fun i => by rw [scale_neg]; exact (site_relations i).xz⟩
  · rw [←y_halfSpin]
    rcases hb with rfl|rfl|rfl
    · exact ⟨Z,-I,z_axis,by simp,fun i => by rw [scale_neg]; exact (site_relations i).yx⟩
    · refine ⟨Y,0,y_axis,by simp,fun i => ?_⟩
      rw [zero_smul ℂ (site Y i)]
      exact (site_relations i).yy
    exact ⟨X,I,x_axis,by simp,fun i => (site_relations i).yz⟩
  rw [←z_halfSpin]
  rcases hb with rfl|rfl|rfl
  · exact ⟨Y,I,y_axis,by simp,fun i => (site_relations i).zx⟩
  · exact ⟨X,-I,x_axis,by simp,fun i => by rw [scale_neg]; exact (site_relations i).zy⟩
  refine ⟨Z,0,z_axis,by simp,fun i => ?_⟩
  rw [zero_smul ℂ (site Z i)]
  exact (site_relations i).zz

theorem spin_total (N : ℕ) (A : Single) : halfSpin N A = ∑ i : Fin N, site A i := by
  rw [halfSpin,CollectiveTraces.sumLocal,smul_sum]
  rfl

theorem spin_star (N : ℕ) (ha : Axis A) : star (halfSpin N A) = halfSpin N A := by
  simp only [spin_total,star_sum_op,ha.site_star]

def spinMean (N : ℕ) (A : Single) : Op N := (((N:ℝ)⁻¹:ℝ):ℂ) • halfSpin N A

theorem mean_star (N : ℕ) (ha : Axis A) : star (spinMean N A) = spinMean N A := by
  rw [spinMean,star_smul (((N:ℝ)⁻¹:ℝ):ℂ),Complex.star_def,Complex.conj_ofReal,spin_star N ha]

theorem mean_norm (hn : 0 < N) (ha : Axis A) : ‖spinMean N A‖ ≤ 1 := by
  rw [spinMean,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ (show (0:ℝ)<N by positivity)).mpr
  rw [spin_total]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ _i : Fin N, (1:ℝ)) (sum_le_sum fun i _ => ?_) ?_)
  · exact (ha.site_norm i).trans (by norm_num)
  simp

theorem mean_array (hn : 0 < N) (W : Mat N) (ha : Axis A) (hb : Axis B) :
    ArrayBound W (fun i => row B (W i) * spinMean N A) 2 := by
  obtain ⟨C,z,hc,hz,he⟩ := spin_site N ha hb
  let w : ℂ := -(((N:ℝ)⁻¹:ℝ):ℂ)*z
  have hw : ‖w‖ ≤ 1 := by
    unfold w
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
  have hi (i : Fin N) :
      row B (W i) * spinMean N A = spinMean N A * row B (W i) + w • row C (W i) := by
    have hr : ad (halfSpin N A) (row B (W i)) = z • row C (W i) := by
      simp only [row,map_sum,map_smul,he,smul_sum,smul_smul]
      exact sum_congr rfl fun j _ => by rw [mul_comm]
    rw [add_comm,←sub_eq_iff_eq_add,←ad_eq,ad_left,spinMean,ad_scale_left,hr]
    simp only [w,neg_mul,scale_neg,smul_smul]
  simp_rw [hi]
  exact (((field_array W hb).left zero_le_one (fun _ => mean_norm hn ha)).add
    ((field_array W hc).scale w)).mono (by linarith only [hw])

theorem mean_form (hn : 0 < N) (W : Mat N) (ha : Axis A) (v : Space N) :
    fieldForm W (spinMean N A v) ≤ 13*fieldForm W v := by
  have hu := ((spinMean N A).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (mean_norm hn ha))
  have hv := (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (form_norm W v)
  have hm (B : Single) (hb : Axis B) := (mean_array hn W ha hb).estimate v
  simp only [mul_apply_eq_comp] at hm
  rw [fieldForm_eq W (spinMean N A v)]
  linarith only [hv,hm X x_axis,hm Y y_axis,hm Z z_axis]

theorem FormBound.right_mean (h : FormBound W T a) (hn : 0 < N) (ha : Axis A) :
    FormBound W (T * spinMean N A) (13*a) := by
  refine ⟨mul_nonneg (by norm_num) h.nonneg,fun u v => ?_⟩
  rw [mul_apply_eq_comp]
  refine (h.estimate _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (mean_form hn W ha v) h.nonneg,
    mul_nonneg h.nonneg (form_nonneg W u)]

theorem FormBound.left_mean (h : FormBound W T a) (hn : 0 < N) (ha : Axis A) :
    FormBound W (spinMean N A * T) (13*a) := by
  refine ⟨mul_nonneg (by norm_num) h.nonneg,fun u v => ?_⟩
  rw [mul_apply_eq_comp,←ContinuousLinearMap.adjoint_inner_left,
    ←ContinuousLinearMap.star_eq_adjoint,mean_star N ha]
  refine (h.estimate _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (mean_form hn W ha u) h.nonneg,
    mul_nonneg h.nonneg (form_nonneg W v)]

end Squeezing.WeightedTorque
