import Kpz.Transport.LogAverageKernel

/-!
# A weighted integral bound for frequency errors

If a bounded function vanishes at least to order a at zero, its
absolute integral against the fractional-moment kernel of order p
is controlled for 0 < p < a. Leaving the splitting point free gives
an explicit power bound when the coefficient at zero tends to zero.
-/

noncomputable section

open Real Filter Set MeasureTheory
namespace Kpz.Profile.Frequency

open Kpz.Transport

lemma weighted_power {f : ℝ → ℝ} (hf : Measurable f) {A B R p a : ℝ} (hR : 0 < R)
    (hp : 0 < p) (ha : p < a) (hs : ∀ t, 0 < t → |f t| ≤ A*t^a)
    (hl : ∀ t, 0 < t → |f t| ≤ B) :
    IntegrableOn (fun t => f t * weight p t) (Ioi 0) ∧
    |∫ t in Ioi 0, f t * weight p t| ≤ A * (R^(a-p)/(a-p)) + B * (R^(-p)/p) := by
  have hm : Measurable (fun t => f t * weight p t) := by unfold weight; fun_prop
  have h₁ : IntegrableOn (fun t : ℝ => A * t^(a-p-1)) (Ioc 0 R) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
      (by linarith : -1 < a-p-1)).1.const_mul A
  have h₂ := (integrableOn_Ioi_rpow_of_lt (by linarith : -1-p < -1) hR).const_mul B
  have hs' : ∀ᵐ t ∂volume.restrict (Ioc 0 R), ‖f t * weight p t‖ ≤ A*t^(a-p-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _)]
    refine (mul_le_mul_of_nonneg_right (hs _ ht.1) (weight_nonneg _ _)).trans_eq ?_
    rw [weight,abs_of_pos ht.1,mul_assoc,← Real.rpow_add ht.1,show a+(-1-p)=a-p-1 by ring]
  have hl' : ∀ᵐ t ∂volume.restrict (Ioi R), ‖f t * weight p t‖ ≤ B*t^(-1-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := hR.trans ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _)]
    refine (mul_le_mul_of_nonneg_right (hl _ ht') (weight_nonneg _ _)).trans_eq ?_
    rw [weight,abs_of_pos ht']
  have hi₁ : IntegrableOn (fun t => f t * weight p t) (Ioc 0 R) :=
    h₁.mono' hm.aestronglyMeasurable hs'
  have hi₂ : IntegrableOn (fun t => f t * weight p t) (Ioi R) :=
    h₂.mono' hm.aestronglyMeasurable hl'
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine ⟨hi₁.union hi₂,?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi₁ hi₂]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le h₁ hs').trans_eq ?_
    rw [integral_const_mul,← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith)),sub_add_cancel,
      Real.zero_rpow (sub_pos.mpr ha).ne',sub_zero]
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h₂ hl').trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) hR,show -1-p+1 = -p by ring]
  ring

lemma weighted_rate {f : ℝ → ℝ} (hf : Measurable f) {A B p a h : ℝ} (hh : 0 < h)
    (hp : 0 < p) (ha : p < a) (hs : ∀ t, 0 < t → |f t| ≤ A*h*t^a)
    (hl : ∀ t, 0 < t → |f t| ≤ B) :
    IntegrableOn (fun t => f t * weight p t) (Ioi 0) ∧
    |∫ t in Ioi 0, f t * weight p t| ≤ (A / (a-p) + B / p) * h^(p/a) := by
  have ha' := hp.trans ha
  obtain ⟨hi,hb⟩ := weighted_power hf (by positivity : 0 < h^(-1/a)) hp ha hs hl
  refine ⟨hi,hb.trans_eq ?_⟩
  have he : h * (h^(-1/a))^(a-p) = h^(p/a) := by
    rw [← Real.rpow_mul hh.le,mul_comm h,← Real.rpow_add_one hh.ne']
    congr 1
    field_simp
    ring
  rw [← Real.rpow_mul hh.le (z := -p),show (-1/a)*(-p) = p/a by ring]
  linear_combination A / (a-p) * he

end Kpz.Profile.Frequency
