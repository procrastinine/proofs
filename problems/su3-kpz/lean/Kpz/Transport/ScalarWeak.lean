import Kpz.Transport.ScalarSupport
import Kpz.LaxChain.Spreading

/-! # Weak convergence of the scalar charge at zero momentum -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Kpz.Transport.Scalar

lemma charge_test_at {x y δ e : ℝ} (hp : Parameters x y) (hδ : 0 < δ) (he : 0 ≤ e)
    (f : ℝ →ᵇ ℝ) (hf : ∀ w : ℝ, |w| < δ → ‖f w-f 0‖ ≤ e) :
    ‖(∫ w, f w ∂S x y) - f 0‖ ≤ e + 2*‖f‖*((x^6)^2*2/δ^2) := by
  let μ := S x y
  have : IsProbabilityMeasure μ := ⟨S_univ hp⟩
  have : IsFiniteMeasure (I x y) := ⟨by rw [I_univ hp]; norm_num⟩
  let A := {w : ℝ | |w| < δ}
  have hA : MeasurableSet A := measurableSet_lt continuous_abs.measurable measurable_const
  let r := fun w => f w-f 0
  have hr : Integrable r μ := (f.integrable μ).sub (integrable_const _)
  have hb : μ.real Aᶜ ≤ (x^6)^2*2/δ^2 := by
    refine (S_le_of_ward (I_univ hp) (model_ward hp) Aᶜ hA.compl δ hδ
      (fun w hw => le_of_not_gt hw)).trans ?_
    have H := measureReal_mono (μ := I x y) (subset_univ Aᶜ)
    simp only [measureReal_def,I_univ hp] at H
    norm_num at H
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (sq_nonneg _)) (sq_nonneg _)
  have hnear := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := r) (measure_lt_top μ A)
    (fun w hw => hf w hw)
  have hfar := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := r) (measure_lt_top μ Aᶜ)
    (fun w (hw : w ∈ Aᶜ) => (norm_sub_le (f w) (f 0)).trans
      (show ‖f w‖+‖f 0‖ ≤ 2*‖f‖ by linarith [f.norm_coe_le_norm w,f.norm_coe_le_norm 0]))
  have hre : ∫ w, r w ∂μ = (∫ w, f w ∂μ) - f 0 := by
    rw [show r = fun w => f w-f 0 from rfl,integral_sub (f.integrable μ) (integrable_const _)]; simp
  change ‖(∫ w, f w ∂μ) - f 0‖ ≤ _
  rw [← hre,← integral_add_compl hA hr]
  refine (norm_add_le _ _).trans (add_le_add (hnear.trans ?_) (hfar.trans ?_))
  · exact mul_le_of_le_one_right he measureReal_le_one
  · exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem charge_weak_zero (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k => ∫ w, f w ∂chargeAt k) (𝓝 0) (𝓝 (f 0)) := by
  rw [← pure_sup_nhdsNE (0:ℝ),tendsto_sup]
  constructor
  · have H : (∫ w, f w ∂chargeAt 0) = f 0 := by rw [chargeAt_zero,integral_dirac]
    rw [← H]; exact tendsto_pure_nhds _ _
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε/2) (by positivity)
    have hz : Tendsto (fun k => (2*‖f‖)*((xAt k^6)^2*2/δ^2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [xAt,Function.comp_def] using
        ((((((rootD_tendsto.comp logScale_tendsto).pow 6).pow 2).mul_const 2).div_const (δ^2)).const_mul (2*‖f‖))
    filter_upwards [parameters_at, self_mem_nhdsWithin,hz.eventually_lt_const (show 0 < ε/2 by positivity)]
      with k hp hk hsmall
    rw [Real.dist_eq,← Real.norm_eq_abs,chargeAt,if_neg (show k ≠ 0 from hk)]
    have hb := charge_test_at hp hδ (show 0 ≤ ε/2 by positivity) f (fun w hw => by
      have hh := hd (x := w) (show dist w 0 < δ by simpa [Real.dist_eq] using hw)
      simpa [Real.dist_eq, Real.norm_eq_abs] using hh.le)
    linarith

end Kpz.Transport.Scalar
