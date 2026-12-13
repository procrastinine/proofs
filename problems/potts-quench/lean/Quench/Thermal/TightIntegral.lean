module

public import Quench.Thermal.Limit

/-!
# Integration of locally uniform limits with tight absolute tails
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

open scoped ENNReal

variable {G : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {R ε : ℝ}

theorem LocallyUniform.tail_limit (h : LocallyUniform G F)
    (hm : ∀ i, AEStronglyMeasurable (G i)) (hi : ∀ᶠ i in atTop, Integrable (G i))
    (ht : ∀ᶠ i in atTop, (∫ x in (Icc (-R) R)ᶜ, |G i x|) ≤ ε) (hε : 0 ≤ ε) :
    IntegrableOn F (Icc (-R) R)ᶜ ∧ (∫ x in (Icc (-R) R)ᶜ, |F x|) ≤ ε := by
  let μ := volume.restrict (Icc (-R) R)ᶜ
  have hl : ∀ᵐ x ∂μ, Tendsto (fun i => G i x) atTop (𝓝 (F x)) :=
    .of_forall fun x => (h _ (isCompact_singleton (x := x))).tendsto_at (mem_singleton _)
  have ha (i : ℕ) : AEStronglyMeasurable (G i) μ := (hm i).restrict
  have hb : liminf (fun i => ∫⁻ x, ‖G i x‖ₑ ∂μ) atTop ≤ ENNReal.ofReal ε := by
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hi,ht] with i h₁ h₂
    have h₃ : Integrable (G i) μ := h₁.integrableOn
    rw [← ofReal_integral_norm_eq_lintegral_eNorm h₃]
    exact ENNReal.ofReal_le_ofReal h₂
  have he := integrable_of_tendsto hl ha (hb.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨he,?_⟩
  have hc := (lintegral_eNorm_le_liminf_of_tendsto hl
    (fun i => (ha i).aemeasurable.eNorm)).trans hb
  rw [← ofReal_integral_norm_eq_lintegral_eNorm he] at hc
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp hc

theorem LocallyUniform.integral_limit (h : LocallyUniform G F) (hc : Continuous F)
    (hm : ∀ i, AEStronglyMeasurable (G i)) (hi : ∀ᶠ i in atTop, Integrable (G i))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ i in atTop, (∫ x in (Icc (-R) R)ᶜ, |G i x|) ≤ ε) :
    Integrable F ∧ Tendsto (fun i => ∫ x, G i x) atTop (𝓝 (∫ x, F x)) := by
  have hF : Integrable F := by
    obtain ⟨R,h₀⟩ := ht 1 one_pos
    have hh := (hc.integrableOn_Icc (a := -R) (b := R)).union
      (h.tail_limit hm hi h₀ zero_le_one).1
    rwa [union_compl_self,integrableOn_univ] at hh
  refine ⟨hF,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨R,h₀⟩ := ht (ε/3) (by positivity)
  have hh := (h.tail_limit hm hi h₀ (by positivity)).2
  have hl : Tendsto (fun i => ∫ x in Icc (-R) R, G i x) atTop (𝓝 (∫ x in Icc (-R) R, F x)) := by
    have hu := h _ (isCompact_Icc (a := -R) (b := R))
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖ + 1)
      (.of_forall fun i => (hm i).restrict) ?_ (hF.norm.integrableOn.add ?_) ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with i h₁
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hd := h₁ x hx
      rw [dist_comm,dist_eq_norm] at hd
      linarith [norm_sub_norm_le (G i x) (F x)]
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hu.tendsto_at hx
  filter_upwards [hi,h₀,Metric.tendsto_nhds.mp hl (ε/3) (by positivity)] with i h₁ h₂ h₃
  have hg := (norm_integral_le_integral_norm (G i)
    (μ := volume.restrict (Icc (-R) R)ᶜ)).trans h₂
  have hf := (norm_integral_le_integral_norm F (μ := volume.restrict (Icc (-R) R)ᶜ)).trans hh
  rw [← integral_add_compl measurableSet_Icc h₁,← integral_add_compl measurableSet_Icc hF]
  have hu := dist_add_add_le (∫ x in Icc (-R) R, G i x) (∫ x in (Icc (-R) R)ᶜ, G i x)
    (∫ x in Icc (-R) R, F x) (∫ x in (Icc (-R) R)ᶜ, F x)
  refine hu.trans_lt ?_
  rw [dist_eq_norm (∫ x in (Icc (-R) R)ᶜ, G i x)]
  linarith [norm_sub_le (∫ x in (Icc (-R) R)ᶜ, G i x) (∫ x in (Icc (-R) R)ᶜ, F x)]

end Quench.Thermal
end
