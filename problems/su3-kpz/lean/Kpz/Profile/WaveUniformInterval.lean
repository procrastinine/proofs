import Kpz.Profile.WaveUniformPotential

/-!
# From spatial increments to a frequency interval

The difference between a variance and its value at zero is the
integral of the response against a nonnegative kernel. Its mass is
the distance to the origin. Truncating the integral has an explicit
cost at both ends of the frequency interval.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

open Kpz.Setting Kpz.Transport

variable {f g F G : ℝ → ℝ} {a x ε R δ : ℝ}

theorem Shape.fitted_current (h : Shape f) (hq : Quotient (current f)) (ha : 0 < a) :
    ∃ u, Function.Even u ∧ Integrable u ∧ ∀ p, response u p = cosine f (a*p) := by
  let u := fun p => a^2 * current f (a*p)
  refine ⟨u,fun p => ?_, (hq.integrable.comp_mul_left' ha.ne').const_mul _, fun p => ?_⟩
  · unfold u
    rw [mul_neg, hq.even]
  rw [← h.response_current, response, response]
  unfold u
  ring

theorem Shape.primitive (h : Shape f) (hf : ∀ x, 0 ≤ f x) (hq : Quotient (current f))
    (ha : 0 < a) (x : ℝ) :
    IntegrableOn (Cosine.integrand (fun p => cosine f (a*p)) x) (Ioi 0) ∧
    potential f a x = Cosine.primitive (fun p => cosine f (a*p)) x := by
  obtain ⟨u, he, hi, hr⟩ := h.fitted_current hq ha
  have hh := Step.primitive_variance he hi x
  rw [h.variance_of_response hf he hi hr, funext hr] at hh
  exact hh

def incrementKernel (x t : ℝ) := (1 - cos (t*x)) * weight 1 t

lemma incrementKernel_nonneg (x t : ℝ) : 0 ≤ incrementKernel x t :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (weight_nonneg _ _)

lemma incrementKernel_near (x : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * incrementKernel x t ≤ x^2 := by
  rw [incrementKernel, weight, abs_of_pos ht, show (-1-1:ℝ) = -2 by norm_num,
    Real.rpow_neg ht.le, Real.rpow_two, ← mul_assoc, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  nlinarith only [Real.one_sub_sq_div_two_le_cos (x := t*x)]

lemma incrementKernel_far (x : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * incrementKernel x t ≤ 4 * t^(-2:ℝ) := by
  rw [incrementKernel, weight, abs_of_pos ht, show (-1-1:ℝ) = -2 by norm_num,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (t*x)]) (by positivity)

lemma incrementKernel_mass (x : ℝ) :
    IntegrableOn (incrementKernel x) (Ioi 0) ∧
    (∫ t in Ioi 0, incrementKernel x t) = |x| * momentNormalizer 1 := by
  simpa only [incrementKernel, Real.rpow_one] using!
    fractionalKernel_dilate zero_lt_one (by norm_num) x

lemma primitive_increment (h : ∀ y, IntegrableOn (Cosine.integrand F y) (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun t => F t * incrementKernel x t) (Ioi 0) ∧
    Cosine.primitive F x - Cosine.primitive F 0 =
      (∫ t in Ioi 0, F t * incrementKernel x t) / momentNormalizer 1 := by
  have he : (fun t => F t * incrementKernel x t) =
      Cosine.integrand F x - Cosine.integrand F 0 := by
    funext t
    simp only [incrementKernel, Pi.sub_apply, Cosine.integrand, mul_zero, cos_zero]
    ring
  rw [he]
  refine ⟨(h x).sub (h 0), ?_⟩
  rw [Cosine.primitive, Cosine.primitive, ← sub_div, ← integral_sub (h x) (h 0)]
  rfl

private lemma tails {H : ℝ → ℝ} (he : 0 < ε) (hr : ε ≤ R) (hd : 0 ≤ δ)
    (hi : IntegrableOn H (Ioi 0))
    (hb : ∀ t, 0 < t → |H t| ≤ 2 * incrementKernel x t)
    (hs : ∀ t ∈ Icc ε R, |H t| ≤ δ * incrementKernel x t) :
    |∫ t in Ioi 0, H t| ≤ ε*x^2 + δ*(|x| * momentNormalizer 1) + 4/R := by
  have hR := he.trans_le hr
  have hi₁ : IntegrableOn H (Ioc 0 ε) := hi.mono_set Ioc_subset_Ioi_self
  have hi₂ : IntegrableOn H (Ioi ε) := hi.mono_set (Ioi_subset_Ioi he.le)
  have hi₃ : IntegrableOn H (Ioc ε R) := hi₂.mono_set Ioc_subset_Ioi_self
  have hi₄ : IntegrableOn H (Ioi R) := hi.mono_set (Ioi_subset_Ioi hR.le)
  rw [← Ioc_union_Ioi_eq_Ioi he.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi₁ hi₂,
    ← Ioc_union_Ioi_eq_Ioi hr,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi₃ hi₄,
    add_assoc (ε*x^2)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [← Real.norm_eq_abs]
    have hu : IntegrableOn (fun _ => x^2) (Ioc (0:ℝ) ε) :=
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (norm_integral_le_of_norm_le hu ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      exact (hb t ht.1).trans (incrementKernel_near _ ht.1)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le he.le, sub_zero, smul_eq_mul]
  · obtain ⟨hi',he'⟩ := incrementKernel_mass x
    have hsub : Ioc ε R ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi he.le)
    rw [← Real.norm_eq_abs, ← he']
    refine (norm_integral_le_of_norm_le ((hi'.mono_set hsub).const_mul δ) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      exact hs _ (Ioc_subset_Icc_self ht)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi'
      (.of_forall fun _ => incrementKernel_nonneg _ _) (.of_forall fun _ h => hsub h)) hd
  rw [← Real.norm_eq_abs]
  have hu := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hR).const_mul 4
  refine (norm_integral_le_of_norm_le hu ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact (hb t (hR.trans ht)).trans (incrementKernel_far _ (hR.trans ht))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR,
    show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
  ring

theorem increment_comparison (he : 0 < ε) (hr : ε ≤ R) (hd : 0 ≤ δ)
    (hf : ∀ y, IntegrableOn (Cosine.integrand F y) (Ioi 0))
    (hg : ∀ y, IntegrableOn (Cosine.integrand G y) (Ioi 0))
    (hb : ∀ t, |F t - G t| ≤ 2) (hs : ∀ t ∈ Icc ε R, |F t - G t| ≤ δ) (x : ℝ) :
    |(Cosine.primitive F x - Cosine.primitive F 0) -
      (Cosine.primitive G x - Cosine.primitive G 0)| ≤
        δ * |x| + ε*x^2 + 4/R := by
  obtain ⟨hi, hi'⟩ := primitive_increment hf x
  obtain ⟨hj, hj'⟩ := primitive_increment hg x
  have hm : 1 ≤ momentNormalizer 1 := by rw [Step.momentNormalizer_one]; linarith [pi_gt_three]
  have hm' := zero_lt_one.trans_le hm
  have hb' := tails (x := x) he hr hd (hi.sub hj)
    (fun t _ => by
      rw [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (incrementKernel_nonneg x t)]
      exact mul_le_mul_of_nonneg_right (hb t) (incrementKernel_nonneg _ _))
    (fun t ht => by
      rw [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (incrementKernel_nonneg x t)]
      exact mul_le_mul_of_nonneg_right (hs _ ht) (incrementKernel_nonneg _ _))
  rw [hi', hj', ← sub_div, ← integral_sub hi hj, abs_div, abs_of_pos hm',
    div_le_iff₀ hm']
  have hR := he.trans_le hr
  apply hb'.trans
  linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ ε*x^2 + 4/R) hm]

theorem Shape.increment_comparison (h : Shape f) (hf : ∀ y, 0 ≤ f y)
    (hq : Quotient (current f)) (ha : 0 < a)
    (hg : Quotient g) (hb : ∀ p, |response g p| ≤ 1)
    (he : 0 < ε) (hr : ε ≤ R) (hd : 0 ≤ δ)
    (hs : ∀ p ∈ Icc ε R, |response g p - cosine f (a*p)| ≤ δ) (x : ℝ) :
    |(Step.variance g x - Step.variance g 0) -
      (potential f a x - potential f a 0)| ≤ δ * |x| + ε*x^2 + 4/R := by
  have hp := h.primitive hf hq ha
  have hi := Step.primitive_variance hg.even hg.integrable
  rw [(hi x).2, (hi 0).2, (hp x).2, (hp 0).2]
  refine UniformColour.increment_comparison he hr hd (fun y => (hi y).1)
    (fun y => (hp y).1) ?_ hs x
  exact fun t => (abs_sub _ _).trans (by linarith only [hb t, h.cosine_bound hf (a*t)])

theorem Shape.reject_fit (h : Shape f) (hf : ∀ y, 0 ≤ f y)
    (hm : Integrable (fun y => |y| * f y)) (hq : Quotient (current f))
    (hg : Quotient g) (hb : ∀ p, |response g p| ≤ 1)
    (he : 0 < ε) (hr : ε ≤ R) (hd : 0 ≤ δ)
    {b x y : ℝ} (hb' : 0 ≤ b)
    (hx : δ * |x| + ε*x^2 + 4/R <
      (potential f b x - potential f b 0) - (Step.variance g x - Step.variance g 0))
    (hy : δ * |y| + ε*y^2 + 4/R <
      (Step.variance g y - Step.variance g 0) - (potential f b y - potential f b 0))
    (ha : 0 < a) :
    ∃ p ∈ Icc ε R, δ < |response g p - cosine f (a*p)| := by
  by_contra! hs
  have hh := h.increment_comparison hf hq ha hg hb he hr hd hs
  rcases le_total a b with hu|hu
  · linarith only [hx, h.increment_antitone hf hm ha.le hu x, (abs_le.mp (hh x)).1]
  · linarith only [hy, h.increment_antitone hf hm hb' hu y, (abs_le.mp (hh y)).2]

end Kpz.Profile.UniformColour
