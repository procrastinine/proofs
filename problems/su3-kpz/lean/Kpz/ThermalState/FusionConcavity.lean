import Kpz.ThermalState.FusionDecay

/-!
# Curvature of the end free energy from fusion
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


variable {F : Family d} {J : ℝ} {p b : Field d}

lemma Expansion.fast (h : Expansion F J) (hj : J ≤ 0)
    (ha : OnStrip F) {z : ℕ → ℝ} (hz : Lowest (realPart F) z)
    (a : Jet.Plane d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, z n ≤ M * inverseSquare n := by
  obtain ⟨C,L,hC,he⟩ := h.upper hj
  refine ⟨C*π,by positivity,?_⟩
  filter_upwards [width_limit.eventually (eventually_ge_atTop L)] with n hn
  have hm := integrate_upper (width_pos (a,n)) hC (h.integrable ha _) (fun u => he _ u hn)
  apply le_of_mul_le_mul_left _ (show 0 < amplitude a by linarith [amplitude_one a])
  refine ((hz n).2 a).trans (hm.trans ?_)
  exact le_mul_of_one_le_left (by positivity) (amplitude_one a)

lemma Expansion.positive (h : Expansion F J)
    (ha : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z)
    (he : edgeValue F = driver p (realPart F) b)
    (hp : ∀ i u, p i u ∈ Set.Ioo (0:ℝ) 1) (ht : TailControl p)
    (hb : ∀ i u, 0 ≤ b i u) (hs : ∃ i u, 0 < b i u) : 0 < J := by
  have hf := h.decays.onStrip ha
  have hw := Fusion.positive hf h.decays he hp hb hs
  obtain ⟨i,u,hu⟩ := hs
  obtain ⟨z,hz⟩ := exists_lowest i.1 (realPart F)
  have hn := hz.positive (fun j => mass_positive hf j (h.integrable hf j) (hw j))
  have hc := hz.recurrence hf (h.integrable hf) he (fun j x => (hw j x).le) hb ht
    (fun n => (hn n).le)
  by_contra! hJ
  obtain ⟨M,hM,hm⟩ := h.fast hJ hf hz i.1
  exact hc.slow hn hM hm

/-- Differentiating along one affine path identifies the coefficient of the
second variation as strictly positive, provided the source is nontrivial. -/
theorem strict_curvature {Z : ℝ → Family d} {B D : Field d}
    (h : Regular Z) (he : ∀ t, Equation (Z t) (line B D t)) (t : ℝ)
    (ht : Small (tilt (logarithm (Z t)) (line B D t)))
    (hd : Expansion (second Z t) J)
    (hs : ∃ i u, tilt (realPart (first Z t)) D i u ≠ 0) :
    0 < J := by
  apply hd.positive (fun i _ hz => h.second.slice t i hz) (curvature h he t)
    (probability_mem _ _) ht.tail (curvatureSource_nonneg _ _ _ _)
  obtain ⟨i,u,hu⟩ := hs
  have hp := probability_mem (Z t) (line B D t) i u
  exact ⟨i,u,mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sq_pos_of_ne_zero hu)⟩

end Kpz.ThermalState.Fusion
