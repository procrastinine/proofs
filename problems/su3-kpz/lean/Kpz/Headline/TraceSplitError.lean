import Kpz.Headline.TraceUndamped
import Kpz.Headline.TraceDyadicGap

/-!
# Removing attenuation from two spatial windows

The modulus lost in multiplying two mean phases is bounded by the sum
of their individual losses. Thus the two spatial contributions can
use different rapidity centres even when they are correlated.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows

open Correlation

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {e h x B N : ℝ} {C : Cutoff}

def splitDifference (C : Cutoff) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (h x e : ℝ) :=
  oscillation C G e (x+1/h) 0 - oscillation C (shiftedField G h) e (1/h) 0

private lemma attenuation_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    damped (a+b+(a+b)) 0 0 ≤ damped (a+a) 0 0 + damped (b+b) 0 0 := by
  have h₁ : 0 ≤ 1-exp (-(a+a)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h₂ : 0 ≤ 1-exp (-(b+b)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  simp only [damped,sub_zero,cos_zero,mul_one]
  rw [show -(a+b+(a+b)) = -(a+a) + -(b+b) by ring,Real.exp_add]
  linarith only [mul_nonneg h₁ h₂]

private lemma attenuation_pair {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |2*(1-(Complex.exp (-(a:ℂ)+p*Complex.I)*Complex.exp (-(b:ℂ)+(-q:ℂ)*Complex.I)).re) -
      ‖UniformColour.phase p-UniformColour.phase q‖^2| ≤
      damped (a+a) 0 0 + damped (b+b) 0 0 := by
  rw [← Complex.exp_add,show -(a:ℂ)+p*Complex.I+(-(b:ℂ)+(-q:ℂ)*Complex.I) =
      -((a+b:ℝ):ℂ)+((p-q:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_re]
  simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
    neg_zero,add_zero,zero_add]
  rw [norm_sub_rev (UniformColour.phase p),phase_sub,norm_sub_rev (1:ℂ)]
  have hw := (attenuation_error (z := p-q) (add_nonneg ha hb)).trans (attenuation_sum ha hb)
  simpa only [damped,zero_sub,cos_neg,sub_zero] using hw

omit [MeasurableSpace Ω] [NeZero d] [NeZero (d-1)] in
private lemma pointwise {y : Ω} (ha : 0 ≤ chargeLoss C G e (x+1/h) 0 y)
    (hb : 0 ≤ chargeLoss C (shiftedField G h) e (1/h) 0 y) :
    |2*loss (splitSignal C G h x e) y-‖splitDifference C G h x e y‖^2| ≤
      selfDamping (chargeLoss C G e (x+1/h) 0) y+
      selfDamping (chargeLoss C (shiftedField G h) e (1/h) 0) y := by
  have h₁ : chargeLoss C (shiftedField G h) e (-1/h) 0 =
      chargeLoss C (shiftedField G h) e (1/h) 0 := by
    simpa only [neg_zero,neg_div] using Anchor.conjugate (shiftedField G h) C e (1/h) 0
  have h₂ : reading C (shiftedField G h) e (-1/h) 0 =
      -reading C (shiftedField G h) e (1/h) 0 := by
    simpa only [neg_zero,neg_div] using reading_neg C (shiftedField G h) e (1/h) 0
  simp only [Correlation.loss,splitSignal,Pi.mul_apply,Correlation.signal,h₁,h₂,Pi.neg_apply,Complex.ofReal_neg,
    splitDifference,Pi.sub_apply,oscillation,Function.comp_apply,selfDamping]
  exact attenuation_pair ha hb

lemma split_error [SFinite D.ν] (hf : Version D F G) (hi : Isometry D G Q)
    (w : Cell.Window C d B e N) (h x : ℝ)
    (hu : MemLp (splitDifference C G h x e) 2 D.ν) :
    |2*total D.ν (splitSignal C G h x e)-lpNorm (splitDifference C G h x e) 2 D.ν^2| ≤
      2*continuumCost Q w.bounds w.positive w.positive (x+1/h) 0 +
      2*continuumCost Q w.bounds w.positive w.positive (1/h) 0 := by
  let : SFinite (translate D h).ν := inferInstanceAs (SFinite D.ν)
  obtain ⟨ha,hi₁,h₁⟩ := hf.self_damping hi w (x+1/h) 0
  obtain ⟨hb,hi₂,h₂⟩ := (hf.translate h).self_damping (hi.translate h) w (1/h) 0
  have hs := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hm : Measurable (loss (splitSignal C G h x e)) := by
    change Measurable (fun y => 1-(splitSignal C G h x e y).re)
    refine measurable_const.sub (Complex.continuous_re.measurable.comp
      (show Measurable (splitSignal C G h x e) from ?_))
    rw [splitSignal,← strip_mean hf w,← strip_mean (hf.translate h) w]
    exact Measurement.mean_measurable _ |>.mul (Measurement.mean_measurable _)
  have hl : Integrable (fun y => 2*loss (splitSignal C G h x e) y-
      ‖splitDifference C G h x e y‖^2) D.ν :=
    (hi₁.add hi₂).mono' ((measurable_const.mul hm).aestronglyMeasurable.sub hs.1)
      (.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact pointwise (ha y) (hb y))
  have hr : Integrable (fun y => 2*loss (splitSignal C G h x e) y) D.ν := by
    exact (hl.add hs).congr (.of_forall fun y => sub_add_cancel _ _)
  rw [Correlation.total,← integral_const_mul,second_norm hu,← integral_sub hr hs,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [translate] at hi₂ h₂
  rw [←h₁,←h₂,←integral_add hi₁ hi₂]
  apply integral_mono hl.norm (hi₁.add hi₂)
  intro y
  simp only [Pi.add_apply,Real.norm_eq_abs]
  exact pointwise (ha y) (hb y)


lemma single_total [SFinite D.ν] (hf : Version D F G) (hi : Isometry D G Q)
    (w : Cell.Window C d B e N) (x : ℝ) :
    total D.ν (signal C G e x (-1)) = Cell.profile Q C w.bounds.one e (-x) 1 := by
  have hs : Correlation.loss (signal C G e x (-1)) =
      Correlation.loss (signal C G e (-x) 1) := by
    have h₁ := Anchor.conjugate G C e x (-1)
    have h₂ := reading_neg C G e x (-1)
    rw [neg_neg] at h₁ h₂
    funext y
    simp [Correlation.loss,Correlation.signal,Complex.exp_re,h₁,h₂]
  rw [Correlation.total,hs,← strip_mean hf w]
  refine (classical hi (strip hf.measurable hf.unit w (-x) 1)).2.trans ?_
  rw [Cell.profile,dite_eq_left w.positive]
  rfl

end Comparison
end Kpz.Headline.Static
