import Kpz.Profile.WaveStripRows

/-!
# First derivatives in a spectral coordinate

If a square-integrable difference has zero value and derivative at the
origin, every pointwise differentiable version has both properties
almost surely. A single sequence of nonzero real increments suffices.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Kpz.Profile.Cut.Origin

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : ℝ → Lp ℂ 2 μ} {f : X → ℝ → ℂ} {v : X → ℂ}

theorem vanishing (h₀ : F 0 = 0) (hd : HasDerivAt F 0 0)
    (h : ∀ t : ℝ, ∀ᵐ x ∂μ, F t x = f x t)
    (hf : ∀ x, HasDerivAt (f x) (v x) 0) :
    ∀ᵐ x ∂μ, f x 0 = 0 ∧ v x = 0 := by
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => ?_⟩
    change r n ≠ 0
    unfold r
    positivity
  have ht : Tendsto (fun n => (r n)⁻¹ • F (r n)) atTop (𝓝 (0 : Lp ℂ 2 μ)) := by
    simpa only [Function.comp_def,h₀,zero_add,sub_zero] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hr
  obtain ⟨m,hm,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hv (n : ℕ) : ∀ᵐ x ∂μ, ((r n)⁻¹ • F (r n)) x = (r n)⁻¹ • f x (r n) := by
    filter_upwards [h (r n),Lp.coeFn_smul ((r n)⁻¹) (F (r n))] with x hx h'
    rw [h',Pi.smul_apply,hx]
  filter_upwards [hlim,h 0,Lp.coeFn_zero ℂ 2 μ,ae_all_iff.mpr hv] with x hx hzero hz he
  have he₀ : f x 0 = 0 := hzero.symm.trans (by rw [h₀,hz]; rfl)
  refine ⟨he₀,?_⟩
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (hf x)).comp (hr.comp hm.tendsto_atTop)
  simp only [Function.comp_def,zero_add,he₀,sub_zero] at hs
  have hx' : Tendsto (fun n => ((r (m n))⁻¹ • F (r (m n))) x) atTop (𝓝 (0:ℂ)) := by
    simpa only [Function.comp_def,hz,Pi.zero_apply] using hx
  exact tendsto_nhds_unique hs (hx'.congr fun n => he (m n))

end Kpz.Profile.Cut.Origin
