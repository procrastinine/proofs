module

public import Quench.Thermal.AngularTest

/-!
# A distributional front in the transfer direction

For every exponent below two, midpoint moments force reality of
the spatial transfer on the open spacelike square in the sense of
smooth product tests. Here the spectrum may be continuous and its
angular frequencies are unrestricted.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex Quench.Tower

def AngularFront (τ : Measure Transfer) : Prop :=
  ∀ f g : ℝ → ℝ, Interior f → Interior g →
    (∫ p, (centerPacket f g p).im ∂τ) = 0

variable {τ : Measure Transfer} {μ : Measure Lab} {b : ℝ}
    {C : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem TransferGrowth.packet_limit (h : TransferGrowth τ b) (hb : b < 2)
    (hf : Interior f) (hg : Interior g) :
    Tendsto (fun r => dampedPair τ r f g) (𝓝[>] 0)
      (𝓝 (∫ p, (centerPacket f g p).im ∂τ)) := by
  let F (r : ℝ) (p : Transfer) := (centerPacket f g p).im * transferHeat r p
  have hi : Integrable (fun p => (centerPacket f g p).im) τ := (h.packet hb hf hg).im
  have he : (fun r => ∫ p, F r p ∂τ) =ᶠ[𝓝[>] 0] (fun r => dampedPair τ r f g) :=
    eventually_mem_nhdsWithin.mono fun _ hr => (h.damped hr hf hg).symm
  refine Tendsto.congr' he (tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖(centerPacket f g p).im‖) ?_ ?_ hi.norm ?_)
  · exact .of_forall fun r => hi.aestronglyMeasurable.mul
      (transferHeat_positive r).continuous.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine ae_of_all _ fun p => ?_
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ transferHeat r p from (decay_pos _ _).le)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hr)) p.1.coe_nonneg))
  · refine ae_of_all _ fun p => ?_
    have hc : Continuous (fun r => F r p) := by unfold F transferHeat decay;fun_prop
    simpa [F,transferHeat,decay] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem damped_limit_of_bound
    (h : ∀ a ∈ Ioo 0 π, ∃ A : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ q : Lab,
      |q.1| ≤ a → |q.2| ≤ a → ‖centerIm τ r q‖ ≤ A*r)
    (hf : Interior f) (hg : Interior g) :
    Tendsto (fun r => dampedPair τ r f g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,ha,hs⟩ := angularProbe_radius hf hg
  obtain ⟨A,hA⟩ := h a ha
  let M := ∫ q, ‖angularProbe f g q‖
  refine squeeze_zero_norm' (a := fun r => A*r*M) ?_ ?_
  · filter_upwards [hA] with r hr
    rw [dampedPair,show A*r*M = ∫ q, A*r*‖angularProbe f g q‖ by
      rw [integral_const_mul]]
    refine norm_integral_le_of_norm_le ((angularProbe_integrable hf hg).norm.const_mul _)
      (ae_of_all _ fun q => ?_)
    by_cases hh : angularProbe f g q = 0
    · simp [hh]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hr q (hs q hh).1 (hs q hh).2) (norm_nonneg _)
  have ht : Continuous (fun r : ℝ => A*r*M) := by fun_prop
  simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem CylinderSpectrum.damped_limit (h : CylinderSpectrum τ μ C b)
    (hp : ExponentialMoments μ Prod.fst) (hf : Interior f) (hg : Interior g) :
    Tendsto (fun r => dampedPair τ r f g) (𝓝[>] 0) (𝓝 0) := by
  refine damped_limit_of_bound ?_ hf hg
  intro a ha
  obtain ⟨A,hA⟩ := h.center_bound hp ha
  exact ⟨A,eventually_mem_nhdsWithin.mono fun x hx => hA x hx⟩

theorem CylinderSpectrum.angular_front (h : CylinderSpectrum τ μ C b)
    (hp : ExponentialMoments μ Prod.fst) (hb : b < 2) : AngularFront τ :=
  fun _ _ hf hg => tendsto_nhds_unique (h.growth.packet_limit hb hf hg) (h.damped_limit hp hf hg)

end Quench.Thermal
end
