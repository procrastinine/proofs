import Kpz.ThermalState.FusionSlotPhase

/-!
# Regular and singular parts of the physical rational source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


structure StripReal (F : ℂ → ℂ) : Prop where
  analytic : ∀ z, Jet.Strip.inside z → AnalyticAt ℂ F z
  real : ∀ u : ℝ, (F u).im = 0

variable {F H : ℂ → ℂ}

lemma StripReal.add (hf : StripReal F) (hg : StripReal H) :
    StripReal (fun z => F z + H z) :=
  ⟨fun z hz => (hf.analytic z hz).add (hg.analytic z hz),fun u =>
    by rw [Complex.add_im,hf.real,hg.real,add_zero]⟩

lemma StripReal.sub (hf : StripReal F) (hg : StripReal H) :
    StripReal (fun z => F z - H z) :=
  ⟨fun z hz => (hf.analytic z hz).sub (hg.analytic z hz),fun u =>
    by rw [Complex.sub_im,hf.real,hg.real,sub_zero]⟩

lemma StripReal.sum {ι : Type} (S : Finset ι) {g : ι → ℂ → ℂ}
    (h : ∀ j ∈ S, StripReal (g j)) : StripReal (fun z => ∑ j ∈ S, g j z) := by
  refine ⟨fun z hz => Finset.analyticAt_fun_sum _ fun j hj => (h j hj).analytic z hz,?_⟩
  intro u
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun j hj => (h j hj).real u

lemma StripReal.smul (hf : StripReal F) (c : ℝ) : StripReal (fun z => c * F z) :=
  ⟨fun z hz => analyticAt_const.mul (hf.analytic z hz),fun u =>
    by simp [Complex.mul_im,hf.real]⟩

def pairPhase (h : ℝ) (z : ℂ) := phaseDerivative z h - phaseDerivative z (-h)

lemma phase_regular (z : ℂ) (r : ℝ) (h : z.im + r ≠ 0) :
    AnalyticAt ℂ (fun x => phaseDerivative x r) z := by
  have he : z + Complex.I*r ≠ 0 := by
    intro he
    have hm := congrArg Complex.im he
    simp at hm
    exact h hm
  have hd : AnalyticAt ℂ (fun x => x + Complex.I * r) z :=
    analyticAt_id.add analyticAt_const
  exact (analyticAt_const (v:=Complex.I)).div hd he

lemma phase_real {r : ℝ} (hr : 0 < r) (u : ℝ) : (pairPhase r u).im = 0 := by
  rw [pairPhase,phase_difference hr,Complex.ofReal_im]

lemma pair_regular {r : ℝ} (hr : 1/2 < r) : StripReal (pairPhase r) := by
  refine ⟨?_,phase_real (by linarith)⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |z.im| ≤ 1/2 from hz)
  exact (phase_regular z r (by linarith)).sub (phase_regular z (-r) (by linarith))

lemma half_phase (z : ℂ) (hz : z ∈ half) :
    AnalyticAt ℂ (fun x => phaseDerivative x (1/2)) z :=
  phase_regular z _ (by linarith [hz.1])

lemma half_pole (hf : StripReal F) : ∃ G, Pole (fun z => F z + pairPhase (1/2) z) 0 G := by
  refine ⟨fun z => (z-tip)*(F z+phaseDerivative z (1/2))-Complex.I,?_,?_,?_,?_,?_⟩
  · intro u
    exact (hf.analytic _ (inside_real u)).add
      ((half_phase _ (real_mem u)).sub (phase_regular _ _ (by norm_num)))
  · intro u
    rw [Complex.add_im,hf.real,phase_real (by norm_num),add_zero]
  · intro z hz
    exact ((analyticAt_id.sub analyticAt_const).mul
      ((hf.analytic z (half_inside hz)).add (half_phase z hz))).sub analyticAt_const
  · simp
  · intro u
    have ht : (u:ℂ)-tip ≠ 0 := by
      intro hh
      have hm := congrArg Complex.im hh
      norm_num [tip] at hm
    have he : (u:ℂ) + Complex.I*((↑(-(1/2:ℝ))):ℂ) = u-tip := by
      unfold tip; push_cast; ring
    simp only [zero_add,pow_one,pairPhase,phaseDerivative,he]
    rw [← add_sub_assoc, mul_sub,mul_div_cancel₀ _ ht]

end Kpz.ThermalState.Fusion
