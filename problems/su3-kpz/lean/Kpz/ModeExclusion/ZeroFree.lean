import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Entire functions without zeros and Gaussian laws

An entire function `M` without zeros and with `|M(z)| ≤ exp(C(1+|z|²))` is the exponential of a
polynomial of degree at most two (`exp_quadratic`). Consequently a real probability law with
`∫ e^{tx} dρ ≤ exp(C(1+t²))` whose moment generating function has no complex zeros is Gaussian
(`gaussian_of_zero_free`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped NNReal

namespace Kpz.ModeExclusion

/-! ### Entire functions -/

/-- A nonvanishing function on a disk has a logarithm there. -/
lemma exists_log_ball {M : ℂ → ℂ} (hM : Differentiable ℂ M) (h0 : ∀ z, M z ≠ 0) (h1 : M 0 = 1)
    {R : ℝ} (hR : 0 < R) : ∃ h : ℂ → ℂ, h 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, HasDerivAt h (deriv M z / M z) z) ∧
      ∀ z ∈ ball (0 : ℂ) R, Complex.exp (h z) = M z := by
  have hd : DifferentiableOn ℂ (fun z => deriv M z / M z) (ball 0 R) :=
    ((hM.deriv).div hM h0).differentiableOn
  obtain ⟨h, hh0, hh⟩ := (hd.isExactOn_ball).with_val_at 0 0
  refine ⟨h, hh0, hh, fun z hz => ?_⟩
  have hc : ∀ w ∈ ball (0 : ℂ) R, HasDerivAt (fun w => M w * Complex.exp (-h w)) 0 w := by
    intro w hw
    have e := (hM w).hasDerivAt.mul ((hh w hw).neg.cexp)
    refine e.congr_deriv ?_
    field_simp [h0 w]
    ring
  have hconst := (convex_ball (0 : ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun w => M w * Complex.exp (-h w))
    (fun w hw => (hc w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [fderivWithin_of_isOpen isOpen_ball hw]
      ext
      simpa using (hc w hw).deriv) hz (mem_ball_self hR)
  simp only [hh0, h1, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [Complex.exp_neg] at hconst
  field_simp at hconst
  exact hconst.symm

/-- Linear growth of the logarithmic derivative. -/
lemma log_deriv_growth {M : ℂ → ℂ} (hM : Differentiable ℂ M) (h0 : ∀ z, M z ≠ 0) (h1 : M 0 = 1)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖M z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ 2))) {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖deriv M z / M z‖ ≤ 2 * (C + 1) * (1 + 16 * R ^ 2) / R := by
  obtain ⟨h, hh0, hh, he⟩ := exists_log_ball hM h0 h1 (show 0 < 4 * R by linarith)
  have hre : MapsTo h (ball 0 (4 * R)) {w | w.re ≤ (C + 1) * (1 + 16 * R ^ 2)} := by
    intro w hw
    have h2 : Real.exp (h w).re = ‖M w‖ := by rw [← Complex.norm_exp, he w hw]
    have h3 := (h2.le.trans (hb w))
    have h4 := Real.exp_le_exp.1 h3
    have h5 : ‖w‖ ^ 2 ≤ 16 * R ^ 2 := by
      have := (mem_ball_zero_iff.1 hw).le
      nlinarith [norm_nonneg w]
    change (h w).re ≤ _
    nlinarith [sq_nonneg R]
  have hdiff : DifferentiableOn ℂ h (ball 0 (4 * R)) := fun w hw =>
    (hh w hw).differentiableAt.differentiableWithinAt
  have hbound : ∀ w : ℂ, ‖w‖ ≤ 2 * R → ‖h w‖ ≤ 2 * (C + 1) * (1 + 16 * R ^ 2) := by
    intro w hw
    have h2 := Complex.borelCaratheodory_zero (by positivity) hdiff hre (by linarith)
      (mem_ball_zero_iff.2 (by linarith)) hh0
    refine h2.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h3 : 0 ≤ (C + 1) * (1 + 16 * R ^ 2) := by positivity
    nlinarith
  have hzb : z ∈ ball (0 : ℂ) (4 * R) := mem_ball_zero_iff.2 (by linarith)
  have hder : deriv M z / M z = deriv h z := (hh z hzb).deriv.symm
  rw [hder]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR ?_ fun w hw => ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hR.ne']
    refine hdiff.mono fun w hw => mem_ball_zero_iff.2 ?_
    have := mem_closedBall_iff_norm.1 hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < 4 * R := by linarith
  · refine hbound w ?_
    have := mem_sphere_iff_norm.1 hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 2 * R := by linarith

/-- A function of linear growth has a bounded derivative. -/
lemma deriv_bounded {f : ℂ → ℂ} (hfd : Differentiable ℂ f) {C : ℝ} (hC : 0 ≤ C)
    (hlin : ∀ R : ℝ, 0 < R → ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ 2 * (C + 1) * (1 + 16 * R ^ 2) / R) (z : ℂ) :
    ‖deriv f z‖ ≤ 2 * (C + 1) * 17 * 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖z‖ + 1 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; linarith [norm_nonneg z]
  have h2 : ∀ w ∈ sphere z r, ‖f w‖ ≤ 2 * (C + 1) * (1 + 16 * (2 * r) ^ 2) / (2 * r) := by
    intro w hw
    refine hlin (2 * r) (by linarith) w ?_
    have := mem_sphere_iff_norm.1 hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 2 * r := by linarith
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < r)
    hfd.diffContOnCl h2
  refine h3.trans ?_
  rw [div_div, div_le_iff₀ (by positivity)]
  have h4 : 1 + 16 * (2 * r) ^ 2 ≤ 17 * 2 * (2 * r * r) := by nlinarith
  calc 2 * (C + 1) * (1 + 16 * (2 * r) ^ 2) ≤ 2 * (C + 1) * (17 * 2 * (2 * r * r)) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = _ := by ring

lemma affine_of_deriv_bounded {f : ℂ → ℂ} (hfd : Differentiable ℂ f) {B : ℝ}
    (hB : ∀ z, ‖deriv f z‖ ≤ B) (z : ℂ) : f z = f 0 + deriv f 0 * z := by
  have hconst : ∀ z, deriv f z = deriv f 0 := fun z =>
    hfd.deriv.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨w, rfl⟩; exact hB w⟩) z 0
  have hd : ∀ w, HasDerivAt (fun w => f w - deriv f 0 * w) 0 w := fun w =>
    (((hfd w).hasDerivAt).sub ((hasDerivAt_id w).const_mul (deriv f 0))).congr_deriv (by
      rw [hconst w]; ring)
  have h := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
    (fun w => (hd w).deriv) z 0
  simp only [mul_zero, sub_zero] at h
  linear_combination h

lemma exp_of_log_deriv {M : ℂ → ℂ} (hM : Differentiable ℂ M) (h0 : ∀ z, M z ≠ 0) (h1 : M 0 = 1)
    {b c : ℂ} (h : ∀ z, deriv M z / M z = b + 2 * c * z) (z : ℂ) :
    M z = Complex.exp (b * z + c * z ^ 2) := by
  have hd : ∀ w, HasDerivAt (fun w => M w * Complex.exp (-(b * w + c * w ^ 2))) 0 w := by
    intro w
    have e1 : HasDerivAt (fun w => -(b * w + c * w ^ 2)) (-(b + 2 * c * w)) w := by
      refine ((((hasDerivAt_id w).const_mul b).add
        (((hasDerivAt_pow 2 w)).const_mul c)).neg).congr_deriv ?_
      push_cast; ring
    refine ((hM w).hasDerivAt.mul e1.cexp).congr_deriv ?_
    rw [← h w]
    field_simp [h0 w]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
  simp only [h1, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    neg_zero, Complex.exp_zero, mul_one] at h2
  rw [Complex.exp_neg] at h2
  field_simp at h2
  rw [h2]; congr 1; ring

/-- **An entire function of order two without zeros is the exponential of a quadratic
polynomial.** -/
theorem exp_quadratic {M : ℂ → ℂ} (hM : Differentiable ℂ M) (h0 : ∀ z, M z ≠ 0) (h1 : M 0 = 1)
    {C : ℝ} (hb : ∀ z, ‖M z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ 2))) :
    ∃ b c : ℂ, ∀ z, M z = Complex.exp (b * z + c * z ^ 2) := by
  have hC : 0 ≤ C := by
    have h := hb 0
    rw [h1, norm_one, norm_zero] at h
    have := Real.one_le_exp_iff.1 h
    linarith
  have hfd : Differentiable ℂ fun z => deriv M z / M z := (hM.deriv).div hM h0
  have h2 := affine_of_deriv_bounded hfd (deriv_bounded hfd hC fun R hR z hz =>
    log_deriv_growth hM h0 h1 hC hb hR hz)
  refine ⟨deriv M 0 / M 0, deriv (fun z => deriv M z / M z) 0 / 2,
    exp_of_log_deriv hM h0 h1 fun z => (h2 z).trans ?_⟩
  ring

/-! ### Gaussian laws -/

/-- The law `ρ` has exponential moments of Gaussian size. -/
def GaussianTails (ρ : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) ρ ∧
    ∫ x, Real.exp (t * x) ∂ρ ≤ Real.exp (C * (1 + t ^ 2))

lemma GaussianTails.expSet {ρ : Measure ℝ} (h : GaussianTails ρ) :
    integrableExpSet id ρ = Set.univ := by
  obtain ⟨C, h⟩ := h
  exact Set.eq_univ_of_forall fun t => (h t).1

lemma GaussianTails.differentiable {ρ : Measure ℝ} (h : GaussianTails ρ) :
    Differentiable ℂ (complexMGF id ρ) := fun z =>
  (hasDerivAt_complexMGF (by rw [h.expSet, interior_univ]; exact Set.mem_univ _)).differentiableAt

/-- **A law with Gaussian tails whose moment generating function has no complex zeros is
Gaussian.** -/
theorem gaussian_of_zero_free {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (h : GaussianTails ρ)
    (h0 : ∀ z, complexMGF id ρ z ≠ 0) : ∃ (m : ℝ) (v : ℝ≥0), ρ = gaussianReal m v := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h2 := (hC 0).2
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    have := Real.one_le_exp_iff.1 h2
    linarith
  have h1 : complexMGF id ρ 0 = 1 := by simp [complexMGF]
  obtain ⟨b, c, hbc⟩ := exp_quadratic (GaussianTails.differentiable ⟨C, hC⟩) h0 h1 (C := C)
    fun z => by
      refine (norm_complexMGF_le_mgf).trans ((hC z.re).2.trans (Real.exp_le_exp.2 ?_))
      have : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
      nlinarith
  have hmgf : ∀ t : ℝ, mgf id ρ t = Real.exp (b.re * t + c.re * t ^ 2) := fun t => by
    have h2 := congrArg norm (hbc t)
    rw [complexMGF_ofReal, Complex.norm_real, Real.norm_of_nonneg mgf_nonneg, Complex.norm_exp] at h2
    rw [h2, ← Complex.ofReal_pow, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  have hc : 0 ≤ c.re := by
    have h2 : ∀ t : ℝ, -(b.im * t) - c.re * t ^ 2 ≤ 0 := fun t => by
      have h3 := norm_complexMGF_le_mgf (X := id) (μ := ρ) (z := t * Complex.I)
      rw [hbc, Complex.norm_exp] at h3
      have e1 : (t * Complex.I : ℂ).re = 0 := by simp
      have e2 : (b * (t * Complex.I) + c * (t * Complex.I) ^ 2).re = -(b.im * t) - c.re * t ^ 2 := by
        have e3 : b * (t * Complex.I) + c * (t * Complex.I) ^ 2
            = b * Complex.I * (t : ℝ) + -c * ((t ^ 2 : ℝ) : ℂ) := by
          rw [mul_pow, Complex.I_sq]; push_cast; ring
        rw [e3, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.mul_I_re,
          Complex.neg_re]
        ring
      rw [e1, e2, mgf_zero] at h3
      exact Real.exp_le_one_iff.1 h3
    have h3 := h2 1
    have h4 := h2 (-1)
    norm_num at h3 h4
    linarith
  refine ⟨b.re, (2 * c.re).toNNReal, ?_⟩
  have h5 : mgf id ρ = mgf id (gaussianReal b.re (2 * c.re).toNNReal) := by
    funext t
    rw [hmgf, mgf_id_gaussianReal]
    beta_reduce
    rw [Real.coe_toNNReal _ (by positivity)]
    congr 1
    ring
  refine Measure.ext_of_complexMGF_id_eq (funext fun z => eqOn_complexMGF_of_mgf h5 ?_)
  rw [GaussianTails.expSet ⟨C, hC⟩, interior_univ]
  exact Set.mem_univ _

end Kpz.ModeExclusion
