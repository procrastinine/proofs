module

public import Kpz.Profile.WaveSchurCells

/-!
# Passing from diagonal mass to mixed integrals

A nonnegative density below a moving majorant can be tested by
truncation against its own limit. Applying this on both sides of the
inequality transfers the known convergence of the diagonal integrals
to the mixed integral.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

variable {F H : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

private lemma truncated_integral (hf : Integrable f)
    (hF : ∀ i, Integrable (F i)) (h₀ : ∀ i s, 0 ≤ F i s)
    (ht : ∀ s, Tendsto (fun i => F i s) atTop (𝓝 (f s))) :
    Tendsto (fun i => ∫ s, (F i ⊓ f) s) atTop (𝓝 (∫ s, f s)) := by
  apply tendsto_integral_of_dominated_convergence f
    (fun i => ((hF i).inf hf).aestronglyMeasurable) hf
  · intro i
    filter_upwards with s
    have h := ge_of_tendsto (ht s) (.of_forall (fun j => h₀ j s))
    rw [norm_of_nonneg (show 0 ≤ (F i ⊓ f) s from le_min (h₀ i s) h)]
    exact min_le_right _ _
  filter_upwards with s
  have ht' := (ht s).min (tendsto_const_nhds (x:=f s))
  rwa [min_self] at ht'

lemma integral_under_moving_bound (hf : Integrable f) (hg : Integrable g)
    (hF : ∀ i, Integrable (F i)) (hH : ∀ i, Integrable (H i))
    (h₀ : ∀ i s, 0 ≤ F i s) (hh : ∀ i s, F i s ≤ H i s)
    (ht : ∀ s, Tendsto (fun i => F i s) atTop (𝓝 (f s)))
    (hu : ∀ s, Tendsto (fun i => H i s) atTop (𝓝 (g s)))
    (hv : Tendsto (fun i => ∫ s, H i s) atTop (𝓝 (∫ s, g s))) :
    Tendsto (fun i => ∫ s, F i s) atTop (𝓝 (∫ s, f s)) := by
  have hleft := truncated_integral hf hF h₀ ht
  have hright := hv.sub (truncated_integral (hg.sub hf) (F:=fun i => H i - F i)
    (fun i => (hH i).sub (hF i)) (fun i s => sub_nonneg.mpr (hh i s))
    (fun s => (hu s).sub (ht s)))
  simp only [Pi.sub_apply, integral_sub hg hf, sub_sub_cancel] at hright
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hleft hright ?_ ?_
  · exact fun i => integral_mono ((hF i).inf hf) (hF i) inf_le_left
  intro i
  have he := integral_mono (((hH i).sub (hF i)).inf (hg.sub hf))
    ((hH i).sub (hF i)) inf_le_left
  simp only [Pi.sub_apply,integral_sub (hH i) (hF i)] at he
  exact le_sub_comm.mpr he

/-- An increasing differentiable distribution function with continuous
derivative has total density one. -/
lemma derivative_mass {p : ℝ → ℝ} (hc : Continuous f) (h₀ : ∀ s, 0 ≤ f s)
    (hd : ∀ s, HasDerivAt p (f s) s)
    (hl : Tendsto p atBot (𝓝 0)) (hr : Tendsto p atTop (𝓝 1)) :
    Integrable f ∧ (∫ s, f s) = 1 := by
  have hm : Integrable f := by
    refine integrable_of_intervalIntegral_norm_tendsto (1-0)
      (fun _ => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot (tendsto_id (α:=ℝ)) ?_
    simp only [norm_of_nonneg (h₀ _)]
    refine (hr.sub (hl.comp tendsto_neg_atTop_atBot)).congr' (.of_forall fun s => ?_)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hc.intervalIntegrable _ _)).symm
  exact ⟨hm,by simpa using integral_of_hasDerivAt_of_tendsto hd hm hl hr⟩

end Kpz.Profile.Schur
