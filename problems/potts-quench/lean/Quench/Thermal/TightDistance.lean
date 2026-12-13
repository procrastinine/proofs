module

public import Quench.Thermal.TightIntegral

/-!
# Convergence in integral norm and a bound for all bounded detectors
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {G : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {R ε : ℝ}

theorem LocallyUniform.norm_limit (h : LocallyUniform G F) (hc : Continuous F)
    (hm : ∀ i, AEStronglyMeasurable (G i)) (hi : ∀ᶠ i in atTop, Integrable (G i))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ i in atTop, (∫ x in (Icc (-R) R)ᶜ, |G i x|) ≤ ε) :
    Integrable F ∧ Tendsto (fun i => ∫ x, |G i x - F x|) atTop (𝓝 0) := by
  have hF := (h.integral_limit hc hm hi ht).1
  have he : LocallyUniform (fun i x => |G i x - F x|) (fun _ => 0) := by
    rw [locallyUniform_iff continuous_const]
    intro y a hy
    have hy' := (((locallyUniform_iff hc).mp h y a hy).sub ((hc.tendsto a).comp hy)).abs
    simpa only [Function.comp_apply,sub_self,abs_zero] using hy'
  have hi' : ∀ᶠ i in atTop, Integrable (fun x => |G i x - F x|) :=
    hi.mono fun _ h₁ => (h₁.sub hF).abs
  have hh : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ᶠ i in atTop, (∫ x in (Icc (-R) R)ᶜ, abs |G i x - F x|) ≤ ε := by
    intro ε hε
    obtain ⟨R,h₁⟩ := ht (ε/2) (by positivity)
    have h₂ := (h.tail_limit hm hi h₁ (by positivity)).2
    refine ⟨R,?_⟩
    filter_upwards [hi,h₁] with i hi h₃
    simp only [abs_abs]
    have h₄ := hi.abs.integrableOn (s := (Icc (-R) R)ᶜ)
    have h₅ := hF.abs.integrableOn (s := (Icc (-R) R)ᶜ)
    refine (integral_mono ((hi.sub hF).abs.integrableOn)
      (h₄.add h₅) (fun x => abs_sub _ _)).trans ?_
    simp only [Pi.add_apply,integral_add h₄ h₅]
    exact (add_le_add h₃ h₂).trans_eq (add_halves ε)
  have hl := (he.integral_limit continuous_const
    (fun i => ((hm i).sub hc.aestronglyMeasurable).norm) hi' hh).2
  rw [integral_zero] at hl
  exact ⟨hF,hl⟩

theorem test_error {G F g : ℝ → ℝ} (hi : Integrable G) (hj : Integrable F)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) :
    |(∫ x, g x * G x) - (∫ x, g x * F x)| ≤ ∫ x, |G x-F x| := by
  have h (x : ℝ) : ‖g x‖ ≤ 1 := hg x
  have h₁ := hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ h)
  have h₂ := hj.bdd_mul hm.aestronglyMeasurable (ae_of_all _ h)
  rw [← integral_sub h₁ h₂]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (h₁.sub h₂).norm (hi.sub hj).norm ?_)
  intro x
  simp only [Pi.sub_apply,← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h x)

end Quench.Thermal
end
