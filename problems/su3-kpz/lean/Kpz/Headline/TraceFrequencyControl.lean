import Kpz.Headline.TraceTransferMany
import Kpz.Headline.TraceDamping
import Kpz.Profile.ScatterGaugeExponential

/-!
# Comparing two damped tests at fixed momentum

Multiplication by a common contraction cannot enlarge a difference.
This permits the phase comparison to ignore the common factor. At very
small momentum we use the sum of the real losses of the full products.
-/

noncomputable section

open MeasureTheory Real
namespace Kpz.Headline.Static.Comparison

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Gauge
open Correlation

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {f g r : Y → ℂ} {v w z : Y → ℝ} {A B L P Q R : ℝ}

/-- The two bounds control the loss from one, and the error made in
dropping the attenuation, respectively. -/
structure Control (μ : Measure Y) (f : Y → ℂ) (v : Y → ℝ) (A P : ℝ) : Prop where
  measurable : Measurable f
  unit : ∀ y, ‖f y‖ ≤ 1
  phase : Integrable v μ
  small : total μ f ≤ A
  attenuation : (∫ y, ‖f y - Abel.phase (-v y)‖ ∂μ) ≤ P

private lemma phase_interval (x y : ℝ) :
    ‖Abel.phase (-x) - Abel.phase (-y)‖ ≤ |x-y| := by
  exact (Abel.phase_lipschitz _ _).trans_eq (by rw [neg_sub_neg,abs_sub_comm])

private lemma bounded_loss {c : ℂ} (h : ‖c‖ ≤ 1) : 1-c.re ∈ Set.Icc (0:ℝ) 2 := by
  have he := abs_le.mp ((Complex.abs_re_le_norm c).trans h)
  constructor <;> linarith

private lemma exp_control {a z : ℝ} (ha : 0 ≤ a) :
    let u := Complex.exp (-(a:ℂ)+(z:ℂ)*Complex.I)
    ‖u‖ ≤ 1 ∧ 1-u.re ≤ a + z^2 ∧ ‖u-Abel.phase (-z)‖ ≤ a := by
  have h : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h₁ : 1-Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
  have hb : ‖Complex.exp (-(a:ℂ)+(z:ℂ)*Complex.I) - Abel.phase (-z)‖ ≤ a := by
    rw [Complex.exp_add,Abel.phase_exp,Complex.ofReal_neg,neg_neg,← sub_one_mul,
      norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,← Complex.ofReal_neg,
      ← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  refine ⟨by simpa [Complex.norm_exp] using h,?_,hb⟩
  have hv := phase_interval z 0
  rw [neg_zero,Abel.phase_zero,sub_zero,norm_sub_rev] at hv
  have hr := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [chord_sq (Abel.phase_norm _),sq_abs] at hr
  have hs := abs_le.mp ((Complex.abs_re_le_norm _).trans hb)
  rw [Complex.sub_re] at hs
  linarith only [hr,hs.1,sq_nonneg z]

private lemma loss_integrable_of_unit (hm : Measurable f) (hu : ∀ y, ‖f y‖ ≤ 1) :
    Integrable (loss f) μ := by
  refine (integrable_const 2).mono'
    (measurable_const.sub (Complex.continuous_re.measurable.comp hm)).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [loss,Real.norm_of_nonneg (bounded_loss (hu y)).1]
  exact (bounded_loss (hu y)).2

namespace Control

lemma blank (μ : Measure Y) [IsProbabilityMeasure μ] :
    Control μ 1 0 0 0 := by
  refine ⟨measurable_const,by simp,integrable_zero _ _ _,?_,?_⟩
  · simp [total,loss]
  simp [Abel.phase_zero]

lemma of_exp {a : Y → ℝ} (hm : Measurable f) (ha : Integrable a μ)
    (hv : Integrable v μ) (hs : Integrable (fun y => (v y)^2) μ)
    (han : ∀ y, 0 ≤ a y)
    (he : ∀ y, f y = Complex.exp (-(a y:ℂ)+(v y:ℂ)*Complex.I))
    (hb : (∫ y, a y ∂μ) ≤ P) (hc : (∫ y, (v y)^2 ∂μ) ≤ B) :
    Control μ f v (P+B) P := by
  have h (y) : ‖f y‖ ≤ 1 ∧ loss f y ≤ a y+(v y)^2 ∧
      ‖f y-Abel.phase (-v y)‖ ≤ a y := by
    rw [loss,he]
    exact exp_control (han y)
  refine ⟨hm,fun _ => (h _).1,hv,?_,?_⟩
  · have hi : Integrable (loss f) μ := loss_integrable_of_unit hm (fun y => (h y).1)
    unfold total
    apply (integral_mono hi (ha.add hs) (fun y => (h y).2.1)).trans
    rw [integral_add' ha hs]
    exact add_le_add hb hc
  exact (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ha (.of_forall fun y => (h y).2.2)).trans hb

lemma loss_integrable (h : Control μ f v A P) : Integrable (loss f) μ :=
  loss_integrable_of_unit h.measurable h.unit

lemma difference_integrable (h : Control μ f v A P) :
    Integrable (fun y => ‖f y-Abel.phase (-v y)‖) μ := by
  have hm : AEStronglyMeasurable (fun y => Abel.phase (-v y)) μ := by
    simp_rw [Abel.phase_exp]
    exact Complex.continuous_exp.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable h.phase.aestronglyMeasurable.neg).neg.mul
        aestronglyMeasurable_const)
  refine (integrable_const 2).mono' (h.measurable.aestronglyMeasurable.sub hm).norm
    (.of_forall fun y => ?_)
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (by rw [Abel.phase_norm];linarith [h.unit y])


omit [IsProbabilityMeasure μ] in
lemma mono (h : Control μ f v A P) (ha : A ≤ B) (hp : P ≤ Q) :
    Control μ f v B Q :=
  ⟨h.measurable,h.unit,h.phase,h.small.trans ha,h.attenuation.trans hp⟩

omit [IsProbabilityMeasure μ] in
lemma total_nonneg (h : Control μ f v A P) : 0 ≤ total μ f :=
  integral_nonneg fun y => (bounded_loss (h.unit y)).1

lemma both (h : Control μ f v A P) (h' : Control μ g w B Q) :
    Control μ (f*g) (v+w) (2*(A+B)) (P+Q) := by
  have hm := h.measurable.mul h'.measurable
  have hu (y) : ‖(f*g) y‖ ≤ 1 := by
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h'.unit y)).trans (h.unit y)
  refine ⟨hm,hu,h.phase.add h'.phase,?_,?_⟩
  · apply le_trans (integral_mono (loss_integrable_of_unit hm hu)
      ((h.loss_integrable.add h'.loss_integrable).const_mul 2)
        (fun y => (loss_pair (h.unit y) (h'.unit y)).1))
    rw [integral_const_mul,integral_add' h.loss_integrable h'.loss_integrable]
    exact mul_le_mul_of_nonneg_left (add_le_add h.small h'.small) (by norm_num)
  apply le_trans (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (h.difference_integrable.add h'.difference_integrable) ?_)
  · rw [integral_add' h.difference_integrable h'.difference_integrable]
    exact add_le_add h.attenuation h'.attenuation
  filter_upwards with y
  simp only [Pi.mul_apply,Pi.add_apply,neg_add,Abel.phase_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Abel.phase (-v y)*g y) _).trans
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Abel.phase_norm,one_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (h'.unit y)) le_rfl

lemma low (h : Control μ f v A P) (h' : Control μ g w B Q) (hr : Control μ r z L R) :
    |total μ (f*r)-total μ (g*r)| ≤ 2*(A+L)+2*(B+L) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (h.both hr).total_nonneg,abs_of_nonneg (h'.both hr).total_nonneg]
  exact add_le_add (h.both hr).small (h'.both hr).small

lemma high (h : Control μ f v A P) (h' : Control μ g w B Q) (hr : Control μ r z L R) :
    |total μ (f*r)-total μ (g*r)| ≤ 4 := by
  have upper {a : Y → ℂ} {b : Y → ℝ} {C D : ℝ} (h : Control μ a b C D) :
      total μ a ≤ 2 := by
    simpa only [total,integral_const,probReal_univ,one_smul] using
      integral_mono h.loss_integrable (integrable_const (2:ℝ))
        (fun y => (bounded_loss (h.unit y)).2)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (h.both hr).total_nonneg,abs_of_nonneg (h'.both hr).total_nonneg]
  linarith [upper (h.both hr),upper (h'.both hr)]

lemma middle (h : Control μ f v A P) (h' : Control μ g w B Q) (hr : Control μ r z L R) :
    |total μ (f*r)-total μ (g*r)| ≤ P+Q+∫ y, |v y-w y| ∂μ := by
  have hi := (h.both hr).loss_integrable
  have hj := (h'.both hr).loss_integrable
  have hv := (h.phase.sub h'.phase).abs
  unfold total
  rw [← integral_sub hi hj]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans (integral_mono (hi.sub hj).abs
    ((h.difference_integrable.add h'.difference_integrable).add hv) ?_)
  · rw [integral_add' (h.difference_integrable.add h'.difference_integrable) hv,
      integral_add' h.difference_integrable h'.difference_integrable]
    exact add_le_add (add_le_add h.attenuation h'.attenuation) le_rfl
  intro y
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,loss]
  rw [sub_sub_sub_cancel_left,abs_sub_comm,←Complex.sub_re,←sub_mul]
  refine ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hr.unit y)).trans
  have hu := norm_sub_le_norm_sub_add_norm_sub (f y) (Abel.phase (-v y)) (g y)
  have hw := norm_sub_le_norm_sub_add_norm_sub (Abel.phase (-v y)) (Abel.phase (-w y)) (g y)
  rw [norm_sub_rev (Abel.phase (-w y))] at hw
  linarith only [hu,hw,phase_interval (v y) (w y)]

end Control
end Kpz.Headline.Static.Comparison
