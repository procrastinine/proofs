module

public import Quench.Thermal.Diamond
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Real frequencies in the midpoint distribution

Continue in angle along the vertical line through the midpoint. This
determines the characteristic function in the entire energy-momentum
plane, including zero spatial frequency.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def jointFourier (ν : Measure Lab) (r t : ℝ) :=
  ∫ q, exp (↑(r*q.1+t*q.2)*I) ∂ν

variable {ν : Measure Lab} {C : ℝ → ℝ → ℝ} {x r : ℝ} {z : ℂ}

theorem base_slit_all (r : ℝ) (hz : z.re ∈ Ioo 0 (2*π)) : base r z ∈ slitPlane := by
  by_cases hi : z.im = 0
  · have he : z = (z.re:ℂ) := by simpa [hi] using (re_add_im z).symm
    have hb : base r z = denominator z.re r := by
      conv_lhs => rw [he,base_real]
      rw [denominator_real]
    rw [hb]
    exact denominator_slit hz (by simpa using width_pos hz)
  rw [mem_slitPlane_iff,base_re,base_im]
  rcases lt_trichotomy z.re π with hs|hs|hs
  · exact Or.inr (mul_ne_zero two_ne_zero (mul_ne_zero
      (Real.sin_pos_of_pos_of_lt_pi hz.1 hs).ne' (Real.sinh_ne_zero.mpr hi)))
  · left
    rw [hs,Real.cos_pi,neg_one_mul,sub_neg_eq_add]
    exact mul_pos zero_lt_two (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
  · have hh : Real.sin z.re < 0 := by
      have hp := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hz.2)
        (show 2*π-z.re < π by linarith)
      simpa using hp
    exact Or.inr (mul_ne_zero two_ne_zero (mul_ne_zero hh.ne (Real.sinh_ne_zero.mpr hi)))

theorem ExponentialMoments.analytic (ht : ExponentialMoments ν Prod.snd)
    (r : ℝ) (hz : z.re ∈ Ioo 0 (2*π)) : AnalyticAt ℂ (midpoint ν r) z := by
  have hw : |π-z.re| < π := by rw [abs_lt];constructor <;> linarith [hz.1,hz.2]
  obtain ⟨a,ha,ha'⟩ := exists_between hw
  have hp := (abs_nonneg _).trans_lt ha
  refine analytic_integral (F := fun w => midpointWave r w)
    (fun w => by unfold midpointWave;fun_prop) (ht a ⟨hp,ha'⟩) ?_
  filter_upwards [((continuous_const.sub continuous_re).abs.tendsto z).eventually
    (gt_mem_nhds ha)] with w hw'
  intro q
  refine ⟨by unfold midpointWave;fun_prop,?_⟩
  rw [midpointWave_norm,ofReal_im,mul_zero,neg_zero,zero_add,Real.exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hw'.le (abs_nonneg _))

theorem angle_identity {F G : ℂ → ℂ} (hf : ∀ w, w.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ F w)
    (hg : ∀ w, w.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ G w)
    (hz : z.re ∈ Ioo 0 (2*π)) (he : ∀ᶠ t : ℝ in 𝓝 0, F (π+t*I) = G (π+t*I)) :
    F z = G z := by
  let S := {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 2*π}
  have hc : Convex ℝ S := (convex_halfSpace_gt reLm.isLinear 0).inter
    (convex_halfSpace_lt reLm.isLinear (2*π))
  have ht : Tendsto (fun t : ℝ => (π:ℂ)+t*I) (𝓝[≠] 0) (𝓝[≠] (π:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh : Continuous (fun t : ℝ => (π:ℂ)+t*I) := by fun_prop
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_iff,mem_singleton_iff] at ht ⊢
    simpa using ht
  have hp : (π:ℂ) ∈ S := ⟨Real.pi_pos,by change π < 2*π;linarith [Real.pi_pos]⟩
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (U := S)
    hf hg hc.isPreconnected hp (ht.frequently (he.filter_mono nhdsWithin_le_nhds).frequently) hz

theorem angle_identity_real {F G : ℂ → ℂ} (hf : ∀ w, w.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ F w)
    (hg : ∀ w, w.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ G w)
    (hz : z.re ∈ Ioo 0 (2*π)) (he : ∀ t ∈ Ioo 0 (2*π), F t = G t) :
    F z = G z := by
  let S := {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 2*π}
  have hc : Convex ℝ S := (convex_halfSpace_gt reLm.isLinear 0).inter
    (convex_halfSpace_lt reLm.isLinear (2*π))
  have ht : Tendsto ofReal (𝓝[≠] π) (𝓝[≠] (π:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => ht (ofReal_injective h)
  have hn : π < 2*π := by linarith [Real.pi_pos]
  have hp : (π:ℂ) ∈ S := ⟨Real.pi_pos,hn⟩
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (U := S)
    hf hg hc.isPreconnected hp (ht.frequently ?_) hz
  have hu : ∀ᶠ t in 𝓝 π, t ∈ Ioo 0 (2*π) := Ioo_mem_nhds Real.pi_pos hn
  exact (hu.filter_mono nhdsWithin_le_nhds).frequently.mono he

theorem base_analytic (r x : ℝ) (hz : z.re ∈ Ioo 0 (2*π)) :
    AnalyticAt ℂ (fun w => base r w ^ (↑(-x):ℂ) / intensity x) z := by
  have hd : DifferentiableOn ℂ (fun w => base r w ^ (↑(-x):ℂ)) {w | w.re ∈ Ioo 0 (2*π)} := by
    intro w hw
    have hb : DifferentiableAt ℂ (base r) w := by unfold base;fun_prop
    exact (hb.cpow_const (base_slit_all r hw)).differentiableWithinAt
  exact (hd.analyticAt ((continuous_re.tendsto z).eventually (isOpen_Ioo.mem_nhds hz))).div_const

theorem midpoint_frequency (ν : Measure Lab) (r t : ℝ) :
    midpoint ν r (π - t*I) = jointFourier ν r t := by
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  rw [midpointWave]
  congr 1
  push_cast
  ring

theorem MidpointPair.jointFourier (h : MidpointPair ν C) (ht : MidpointTails ν)
    (he : Agree C (normalized x)) (r t : ℝ) :
    jointFourier ν r t = ↑((2*(Real.cosh r + Real.cosh t)) ^ (-x) / intensity x) := by
  have hz : ((π:ℂ) - t*I).re ∈ Ioo 0 (2*π) := by
    simp only [sub_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,sub_zero]
    exact ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
  rw [← midpoint_frequency,angle_identity_real (fun _ => ht.2.analytic r)
    (fun _ => base_analytic r x) hz]
  · have hp := mul_pos zero_lt_two (add_pos (Real.cosh_pos r) (Real.cosh_pos t))
    rw [ofReal_div,ofReal_cpow hp.le,base,cos_pi_sub,cos_mul_I,sub_neg_eq_add]
    push_cast
    rfl
  · intro θ hθ
    rw [h.continuation ht he hθ (by simpa using width_pos hθ),denominator_real,base_real]

end Quench.Thermal
end
