import Kpz.Transport.MomentumClipped
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Layer integral of the clipped current and comparison on a frequency interval. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Kpz.Transport
private def layer (v ω : ℝ) : ℝ := if |ω| ≤ v then v^(-2:ℝ) else 0

private lemma layer_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    Integrable (Function.uncurry layer) ((volume.restrict (Ici h)).prod μ) := by
  have H : IntegrableOn (fun v : ℝ => v^(-2:ℝ)) (Ici h) :=
    by rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact integrableOn_Ioi_rpow_of_lt (by norm_num) hh
  exact (H.comp_fst μ).indicator (measurableSet_le (continuous_abs.comp continuous_snd).measurable
    measurable_fst)

private lemma layer_freq (μ : Measure ℝ) (v : ℝ) :
    ∫ ω, layer v ω ∂μ = psi μ v * v^(-2:ℝ) := by
  have e : layer v = (Icc (-v) v).indicator (fun _ => v^(-2:ℝ)) := by
    funext ω; simp only [layer, indicator_apply, mem_Icc, abs_le]
  rw [e, integral_indicator_const _ measurableSet_Icc, smul_eq_mul]; rfl

private lemma layer_point {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    ∫ v in Ici h, layer v ω = clippedInv h ω := by
  have e : (fun v => layer v ω) = (Ici |ω|).indicator (fun v : ℝ => v^(-2:ℝ)) := rfl
  rw [e, setIntegral_indicator measurableSet_Ici, Ici_inter_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) (hh.trans_le (le_max_left _ _))]
  norm_num [clippedInv, Real.rpow_neg_one]

theorem clipped_layer (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    clippedCurrent μ h = ∫ v in Ioi h, psi μ v * v^(-2:ℝ) := by
  rw [← integral_Ici_eq_integral_Ioi]
  calc _ = ∫ ω, (∫ v in Ici h, layer v ω) ∂μ := integral_congr_ae (ae_of_all _ fun ω => (layer_point hh ω).symm)
       _ = ∫ v in Ici h, (∫ ω, layer v ω ∂μ) := (integral_integral_swap (layer_integrable μ hh)).symm
       _ = _ := integral_congr_ae (ae_of_all _ fun v => layer_freq μ v)

private theorem layer_freq_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun v => psi μ v * v^(-2:ℝ)) (Ioi h) := by
  rw [← integrableOn_Ici_iff_integrableOn_Ioi]
  exact (layer_integrable μ hh).integral_prod_left.congr (ae_of_all _ fun v => layer_freq μ v)

/-- A power bound for the mass on one interval controls how much the clipped current
can increase between its endpoints. -/
theorem clipped_slice_le (μ : Measure ℝ) [IsFiniteMeasure μ] {h v a : ℝ} (hh : 0 < h)
    (hhv : h ≤ v) (ha : 0 ≤ a) (bound : ∀ x ∈ Ioc h v, psi μ x ≤ a*x^((2:ℝ)/3)) :
    clippedCurrent μ h ≤ 3*a/h^((1:ℝ)/3) + clippedCurrent μ v := by
  have hv := hh.trans_le hhv
  have H := layer_freq_integrable μ hh
  rw [clipped_layer μ hh, ← Ioc_union_Ioi_eq_Ioi hhv, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (H.mono_set Ioc_subset_Ioi_self) (layer_freq_integrable μ hv), clipped_layer μ hv]
  apply add_le_add_left
  have hi : IntegrableOn (fun x : ℝ => x^(-(4:ℝ)/3)) (Ioi h) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hh
  calc _ ≤ ∫ x in Ioc h v, a*x^(-(4:ℝ)/3) := by
            apply setIntegral_mono_on (H.mono_set Ioc_subset_Ioi_self)
              ((hi.mono_set Ioc_subset_Ioi_self).const_mul a) measurableSet_Ioc
            intro x hx
            have hx0 := hh.trans hx.1
            have h := mul_le_mul_of_nonneg_right (bound x hx) (Real.rpow_nonneg hx0.le (-2))
            rwa [mul_assoc, ← Real.rpow_add hx0, show (2:ℝ)/3 + -2 = -4/3 by norm_num] at h
       _ ≤ ∫ x in Ioi h, a*x^(-(4:ℝ)/3) :=
            setIntegral_mono_set (hi.const_mul a)
              ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx =>
                mul_nonneg ha (Real.rpow_nonneg (hh.trans hx).le _)))
              (ae_of_all _ fun _ hx => hx.1)
       _ = _ := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hh,
              show -(4:ℝ)/3+1 = -(1/3) by norm_num, Real.rpow_neg hh.le]; ring

theorem clipped_total_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ univ = 2)
    {v : ℝ} (hv : 0 < v) : clippedCurrent μ v ≤ 2/v := by
  calc _ ≤ ∫ _ : ℝ, v⁻¹ ∂μ := integral_mono (integrable_clippedInv μ hv) (integrable_const _)
              (clippedInv_le hv)
       _ = _ := by simp [measureReal_def, hμ, div_eq_mul_inv]

end Kpz.Transport
