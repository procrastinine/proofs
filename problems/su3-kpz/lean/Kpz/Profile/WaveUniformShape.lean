module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial profiles and their mean distances

For an even probability density the expected distance to a point
depends in a Lipschitz way on both the point and the scale. The
change with scale is bounded by the change at the origin.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

variable {f : ℝ → ℝ} {a : ℝ}

def cosine (f : ℝ → ℝ) (p : ℝ) := ∫ x, cos (p*x)*f x

lemma cosine_zero (f : ℝ → ℝ) : cosine f 0 = ∫ x, f x := by simp [cosine]

lemma cosine_even (f : ℝ → ℝ) : Function.Even (cosine f) := by
  intro p
  simp only [cosine,neg_mul,cos_neg]

lemma cosine_integrable (hi : Integrable f) (p : ℝ) :
    Integrable (fun x => cos (p*x)*f x) :=
  hi.bdd_mul (c:=1) (by fun_prop) (.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

structure Shape (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  integrable : Integrable f
  even : Function.Even f
  mass : (∫ x, f x) = 1

/-- The variance written in the coordinates of a trial dilation. -/
def potential (f : ℝ → ℝ) (a x : ℝ) := ∫ y, |a*y-x| * f y

theorem potential_origin (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    potential f a 0 = a * ∫ y, |y| * f y := by
  simp only [potential, sub_zero, abs_mul, abs_of_nonneg ha, mul_assoc, integral_const_mul]

lemma integrable_of_height (h : 0 < potential f 1 0) :
    Integrable (fun y => |y| * f y) := by
  rw [potential_origin _ zero_le_one, one_mul] at h
  by_contra hh
  exact h.ne' (integral_undef hh)

theorem potential_nonneg (hf : ∀ x, 0 ≤ f x) (a x : ℝ) : 0 ≤ potential f a x :=
  integral_nonneg fun y => mul_nonneg (abs_nonneg _) (hf y)

theorem potential_integrable (hf : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hm : Integrable (fun x => |x| * f x)) (a x : ℝ) :
    Integrable (fun y => |a*y-x| * f y) := by
  refine ((hm.const_mul |a|).add (hi.const_mul |x|)).mono'
    ((show Continuous (fun y => |a*y-x|) by fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hf _))]
  refine (mul_le_mul_of_nonneg_right (abs_sub (a*y) x) (hf y)).trans_eq ?_
  rw [abs_mul, add_mul, mul_assoc]
  rfl

/-- The discrepancy at the origin controls the entire change of scale.
This uses a common random variable in the two mean distances. -/
theorem potential_width (hf : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hm : Integrable (fun x => |x| * f x)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    |potential f a x - potential f b x| ≤ |potential f a 0 - potential f b 0| := by
  rw [potential_origin _ ha, potential_origin _ hb, ← sub_mul, abs_mul,
    abs_of_nonneg (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (hf y))]
  unfold potential
  rw [← integral_sub (potential_integrable hf hi hm a x) (potential_integrable hf hi hm b x),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hm.const_mul _) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hf y)]
  refine (mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le _ _) (hf y)).trans_eq ?_
  rw [sub_sub_sub_cancel_right, ← sub_mul, abs_mul, mul_assoc]

theorem potential_scale (f : ℝ → ℝ) (ha : 0 ≤ a) (x : ℝ) :
    potential f a (a*x) = a * potential f 1 x := by
  unfold potential
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [one_mul, ← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc])

theorem Shape.increment_antitone (h : Shape f) (hf : ∀ y, 0 ≤ f y)
    (hm : Integrable (fun y => |y| * f y)) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (x : ℝ) :
    potential f b x - potential f b 0 ≤ potential f a x - potential f a 0 := by
  have h₀ : potential f a 0 ≤ potential f b 0 := by
    rw [potential_origin _ ha, potential_origin _ (ha.trans hb)]
    exact mul_le_mul_of_nonneg_right hb
      (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (hf _))
  have hu := potential_width hf h.integrable hm (ha.trans hb) ha x
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at hu
  linarith only [(abs_le.mp hu).2]

theorem Shape.potential_lipschitz (h : Shape f) (hf : ∀ y, 0 ≤ f y)
    (hm : Integrable (fun y => |y| * f y)) (a x y : ℝ) :
    |potential f a x - potential f a y| ≤ |x-y| := by
  unfold potential
  rw [← integral_sub (potential_integrable hf h.integrable hm a x)
    (potential_integrable hf h.integrable hm a y), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.integrable.const_mul |x-y|) ?_).trans_eq ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hf z)]
    refine mul_le_mul_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans_eq ?_) (hf z)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [integral_const_mul, h.mass, mul_one]

theorem Shape.potential_even (h : Shape f) : Function.Even (potential f 1) := by
  intro x
  unfold potential
  rw [← integral_neg_eq_self]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [one_mul, h.even y, neg_sub_neg, abs_sub_comm x y])

theorem Shape.potential_ge (h : Shape f) (hf : ∀ y, 0 ≤ f y)
    (hm : Integrable (fun y => |y| * f y)) (x : ℝ) :
    |x| ≤ potential f 1 x := by
  have he := h.potential_even x
  have hb : 2 * |x| ≤ potential f 1 x + potential f 1 (-x) := by
    unfold potential
    rw [← integral_add (potential_integrable hf h.integrable hm _ _)
      (potential_integrable hf h.integrable hm _ _)]
    have hconst : 2 * |x| = ∫ y, (2*|x|)*f y := by rw [integral_const_mul,h.mass,mul_one]
    rw [hconst]
    refine integral_mono (h.integrable.const_mul _) ((potential_integrable hf h.integrable hm _ _).add
      (potential_integrable hf h.integrable hm _ _)) ?_
    intro y
    dsimp only
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf y)
    have hu := abs_sub (1*y - -x) (1*y-x)
    rw [show 1*y - -x - (1*y-x) = 2*x by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
    linarith only [hu]
  rw [he] at hb
  linarith only [hb]


theorem potential_change (h : Shape f) (hf : ∀ y, 0 ≤ f y) (hp : 0 < potential f 1 0)
    (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |a * potential f 1 (x/a) - b * potential f 1 (x/b)| ≤ |a-b| * potential f 1 0 := by
  rw [← potential_scale f ha.le,← potential_scale f hb.le,mul_div_cancel₀ _ ha.ne',
    mul_div_cancel₀ _ hb.ne']
  refine (potential_width hf h.integrable (integrable_of_height hp) ha.le hb.le x).trans_eq ?_
  rw [potential_origin _ ha.le,potential_origin _ hb.le,potential_origin _ zero_le_one,
    one_mul,← sub_mul,abs_mul,abs_of_nonneg (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (hf y))]

end Kpz.Profile.UniformColour
