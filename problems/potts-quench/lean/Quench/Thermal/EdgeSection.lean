module

public import Quench.Thermal.EdgeWave

/-!
# Separating the interior of a thermal slice from its edges

After the two single-edge terms have been subtracted, at least one
factor in the product of the excesses is exponentially small. The
bound for the integrated remainder is uniform in momentum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def front (κ u : ℝ) := u * sinc (κ*u)

def sliceApprox (x κ u r : ℝ) := cos (κ*r) + edgePair (edgeShift x κ u) u r

theorem front_integral (κ : ℝ) (hu : 0 < u) :
    (∫ r in Ioo (-u) u, cos (κ*r)) = 2*front κ u := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := -1) (b := 1) (fun r => cos (κ*r)) u
  rw [smul_eq_mul,mul_one,mul_neg_one,intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at h
  rw [← h,front,mul_left_comm,← transform_flat]
  simp [coneTransform,mul_assoc]

theorem slice_identity (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (hu : 0 < u) :
    IntegrableOn (sliceApprox x κ u) (Ioo (-u) u) ∧
      (∫ r in Ioo (-u) u, sliceApprox x κ u r) =
        2*front κ u + 2*∫ y in Ioo (0:ℝ) (2*u), edgeShift x κ u y := by
  have hc : IntegrableOn (fun r => cos (κ*r)) (Ioo (-u) u) :=
    (show Continuous (fun r => cos (κ*r)) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi := edge_shift_integrable hx hx' κ u
  have he := edge_pair_integrable hi hu
  refine ⟨hc.add he,?_⟩
  rw [← edge_pair_integral hi hu,← front_integral κ hu]
  exact integral_add hc he

theorem slice_product (x : ℝ) (hr : r ∈ Ioo (-u) u) :
    exp (x*u) / (2*(cosh u-cosh r))^x =
      (1+edgeExcess x (u-r)) * (1+edgeExcess x (u+r)) := by
  have hu : 0 < u := lt_of_le_of_lt (abs_nonneg _) (abs_lt.mpr hr)
  have hv : r/u ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · exact (lt_div_iff₀ hu).mpr (by simpa using hr.1)
    · exact (div_lt_one hu).mpr hr.2
  have h := long_identity x hu hv
  have h₁ := edge_base (sub_pos.mpr hr.2)
  have h₂ := edge_base (show 0 < u+r by linarith [hr.1])
  rw [coneLong,mul_add u,mul_sub u,mul_one,mul_div_cancel₀ _ hu.ne',mul_rpow h₂.1.le h₁.1.le] at h
  have hc := cosh_lt_cosh.mpr ((abs_lt.mpr hr).trans_le (le_abs_self _))
  rw [div_eq_mul_inv,← rpow_neg (by linarith),h,neg_mul,exp_neg]
  unfold edgeExcess
  field_simp
  ring

theorem slice_pointwise (hx : 0 < x) (κ : ℝ) (hr : r ∈ Ioo (-u) u) :
    |exp (x*u) * (cos (κ*r) / (2*(cosh u-cosh r))^x) - sliceApprox x κ u r| ≤
      edgeExcess x u * edgePair (edgeExcess x) u r := by
  have hh : exp (x*u) * (cos (κ*r) / (2*(cosh u-cosh r))^x) - sliceApprox x κ u r =
      cos (κ*r) * (edgeExcess x (u-r) * edgeExcess x (u+r)) := by
    unfold sliceApprox edgePair edgeShift
    rw [mul_div_assoc',mul_comm (exp _),mul_div_assoc,slice_product x hr,
      sub_sub_cancel,show u-(u+r) = -r by ring,mul_neg,cos_neg]
    ring
  have hu : 0 < u := lt_of_le_of_lt (abs_nonneg _) (abs_lt.mpr hr)
  have hp := edge_positive hx hu
  have h₁ := edge_positive hx (sub_pos.mpr hr.2)
  have h₂ := edge_positive hx (show 0 < u+r by linarith [hr.1])
  rw [hh,abs_mul,abs_of_pos (mul_pos h₁ h₂),edgePair]
  refine (mul_le_of_le_one_left (mul_pos h₁ h₂).le (abs_cos_le_one _)).trans ?_
  rcases le_total 0 r with h|h
  · nlinarith [mul_le_mul_of_nonneg_left (edge_antitone hx hu (le_add_of_nonneg_right h)) h₁.le]
  · nlinarith [mul_le_mul_of_nonneg_right (edge_antitone hx hu (show u ≤ u-r by linarith)) h₂.le]

theorem integral_error {g h f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : Measurable f) (hg : IntegrableOn g s) (hi : IntegrableOn h s)
    (hh : ∀ y ∈ s, |f y - g y| ≤ h y) :
    |(∫ y in s, f y) - ∫ y in s, g y| ≤ ∫ y in s, h y := by
  have hb : ∀ᵐ y ∂volume.restrict s, ‖f y-g y‖ ≤ h y :=
    (ae_restrict_mem hs).mono hh
  have hd : IntegrableOn (fun y => f y-g y) s :=
    hi.mono' (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) hb
  have ht : IntegrableOn f s :=
    (hd.add hg).congr_fun (fun _ _ => sub_add_cancel _ _) hs
  rw [← integral_sub ht hg]
  exact norm_integral_le_of_norm_le hi hb

theorem edge_mass_bound (hx : 0 < x) (hx' : x < 1) (u : ℝ) :
    (∫ y in Ioo (0:ℝ) (2*u), edgeExcess x y) ≤ mass x := by
  have hi := shape_integrable hx hx'
  have hs : Ioo (0:ℝ) (2*u) ⊆ Ioi 0 := fun _ hy => hy.1
  rw [← shape_integral hx hx']
  refine (integral_mono_ae ((edge_integrable hx hx').mono_set hs) (hi.mono_set hs)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hy => edge_shape hx' hy.1)).trans ?_
  exact setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => (shape_pos x hy).le)
    (ae_of_all _ hs)

def edgeConstant (x : ℝ) := 4*mass x + 4

theorem edgeConstant_pos (hx : 0 < x) (hx' : x < 1) : 0 < edgeConstant x := by
  have hp := mass_pos hx hx'
  unfold edgeConstant
  positivity

theorem section_error (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (hu : 1 ≤ u) :
    |exp (x*u) * sectionMode x κ u - 2*(front κ u + edgeSignal x κ u)| ≤
      edgeConstant x * exp (-u) := by
  have hp := zero_lt_one.trans_le hu
  obtain ⟨hi,he⟩ := slice_identity hx hx' κ hp
  have hb := integral_error (f := fun r => exp (x*u) * (cos (κ*r) / (2*(cosh u-cosh r))^x))
    measurableSet_Ioo (by fun_prop) hi
    ((edge_pair_integrable (edge_integrable hx hx') hp).const_mul (edgeExcess x u))
    (fun _ hr => slice_pointwise hx κ hr)
  rw [integral_const_mul,he,integral_const_mul,edge_pair_integral (edge_integrable hx hx') hp] at hb
  have hm := (edge_positive hx hp).le
  have h₁ := hb.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (edge_mass_bound hx hx' u) zero_le_two) hm).trans
    (mul_le_mul_of_nonneg_right (edge_small hx' hu) (mul_pos zero_lt_two (mass_pos hx hx')).le))
  have h₂ := (edge_shift_tail hx hx' κ u (show 1 ≤ 2*u by linarith)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -(2*u) ≤ -u by linarith)) zero_le_two)
  rw [sectionMode,edgeConstant]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩

end Quench.Thermal
end
