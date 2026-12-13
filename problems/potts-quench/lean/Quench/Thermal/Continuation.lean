module

public import Quench.Thermal.PowerBound

/-!
# Analytic continuation across the imaginary axis

Local continuations are unique because the complement of the axis is
dense. An isolated point left out by these continuations is removable
under the power bound of the preceding theorem.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex Metric

namespace Quench.Thermal

def offAxis := {z : ℂ | z.re ≠ 0}

def Continues (F : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ G, AnalyticAt ℂ G z ∧ ∀ᶠ w in 𝓝 z, w ∈ offAxis → F w = G w

def extension (F : ℂ → ℂ) (z : ℂ) := (𝓝[offAxis] z).limUnder F

def translate (t : ℝ) (z : ℂ) := z + t*I

variable {F G : ℂ → ℂ} {z c : ℂ} {x b : ℝ}

theorem offAxis_dense : Dense offAxis := by
  rw [Metric.dense_iff]
  intro z r hr
  by_cases h : z.re = 0
  · refine ⟨z + ↑(r/2),?_,?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · exact (show (z + (↑(r/2):ℂ)).re ≠ 0 by simpa [h] using (half_pos hr).ne')
  · exact ⟨z,mem_ball_self hr,h⟩

theorem offAxis_open : IsOpen offAxis := isOpen_ne_fun continuous_re continuous_const

theorem extension_eq (ha : AnalyticAt ℂ G z)
    (h : ∀ᶠ w in 𝓝 z, w ∈ offAxis → F w = G w) : extension F z = G z := by
  have _ := mem_closure_iff_nhdsWithin_neBot.mp (offAxis_dense z)
  have he : F =ᶠ[𝓝[offAxis] z] G := eventually_nhdsWithin_iff.mpr h
  exact Tendsto.limUnder_eq ((ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem Continues.analyticAt (h : Continues F z) : AnalyticAt ℂ (extension F) z := by
  obtain ⟨G,hG,he⟩ := h
  apply hG.congr
  filter_upwards [hG.eventually_analyticAt,he.eventually_nhds] with w hw h
  exact (extension_eq hw h).symm

theorem extends_self (ha : AnalyticAt ℂ F z) : Continues F z :=
  ⟨F,ha,.of_forall fun _ _ => rfl⟩

theorem extension_off (h : AnalyticAt ℂ F z) : extension F z = F z :=
  extension_eq h (.of_forall fun _ _ => rfl)

theorem Continues.of_shift {t : ℝ} (hg : Continues G (translate t z))
    (he : ∀ w ∈ offAxis, F w = G (translate t w)) : Continues F z := by
  obtain ⟨H,hh,h⟩ := hg
  have ha : AnalyticAt ℂ (translate t) z := by unfold translate;fun_prop
  refine ⟨H ∘ translate t,hh.comp ha,?_⟩
  filter_upwards [ha.continuousAt.tendsto.eventually h] with w hw
  intro hw'
  exact (he w hw').trans (hw (show (translate t w).re ≠ 0 by
    simpa [translate] using (show w.re ≠ 0 from hw')))

theorem Continues.of_bound
    (hc : c.re = 0) (h : AxisBound F c x b) (hb : b ≤ 2) (hxb : b < 1+x)
    (hp : ∀ᶠ z in 𝓝[≠] c, Continues F z) : Continues F c := by
  obtain ⟨C,hC,hf⟩ := h
  have he : ∀ᶠ z in 𝓝[≠] c, z ∈ offAxis → extension F z = F z := by
    filter_upwards [hp] with z hz hn
    obtain ⟨g,hg,he⟩ := hz
    exact (extension_eq hg he).trans (he.self_of_nhds hn).symm
  have h' : AxisBound (extension F) c x b := by
    refine ⟨C,hC,?_⟩
    filter_upwards [hf,he] with w hw he'
    intro hn
    rw [he' hn]
    exact hw hn
  have hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ (extension F) z :=
    hp.mono fun _ hz => hz.analyticAt.differentiableAt
  refine ⟨_,h'.removal hc hb hxb hd,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz'
  intro hz
  have hn : z ≠ c := fun he => hz (he.symm ▸ hc)
  rw [Function.update_of_ne hn,hz' hn hz]

theorem translate_re (t : ℝ) (z : ℂ) : (translate t z).re = z.re := by simp [translate]

theorem translate_im (t : ℝ) (z : ℂ) : (translate t z).im = z.im + t := by simp [translate]

theorem translate_add (s t : ℝ) (z : ℂ) :
    translate s (translate t z) = translate (t+s) z := by
  simp [translate,add_mul,add_assoc]

end Quench.Thermal
end
