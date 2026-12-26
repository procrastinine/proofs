import Kpz.ModeExclusion.ProbeArray
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Squared characteristic functions

The squared modulus `keep b v` of the characteristic function of a law `b` in the direction `v` is the
expectation of `cos v(x - y)` for two independent samples. It is multiplicative under convolution. The
trigonometric identities behind `Factor` follow from this expectation.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Kpz.ModeExclusion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

/-- The squared modulus of the characteristic function. -/
def keep (b : Measure V) (v : StrongDual ℝ V) : ℝ := ‖charFunDual b v‖ ^ 2

/-- The quartic term. -/
def quartic (b : Measure V) (v : StrongDual ℝ V) : ℝ :=
  ∫ p : V × V, (1 - Real.cos (v p.1 - v p.2)) ^ 2 ∂(b.prod b)

omit [BorelSpace V] [SecondCountableTopology V] in
lemma keep_nonneg (b : Measure V) (v : StrongDual ℝ V) : 0 ≤ keep b v := sq_nonneg _

lemma keep_eq (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    keep b v = ∫ p : V × V, Real.cos (v p.1 - v p.2) ∂(b.prod b) := by
  have h1 : ((keep b v : ℝ) : ℂ) = ∫ p : V × V, Complex.exp ((v p.1 - v p.2 : ℝ) * Complex.I)
      ∂(b.prod b) := by
    have h2 : (starRingEnd ℂ) (charFunDual b v) = ∫ x, Complex.exp (-(v x * Complex.I)) ∂b := by
      rw [charFunDual_apply, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [keep, Complex.ofReal_pow, ← Complex.mul_conj', h2, charFunDual_apply, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [← Complex.exp_add]
    congr 1; push_cast; ring
  have h3 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h3
  rw [h3, ← RCLike.re_eq_complex_re, ← integral_re]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact Complex.exp_ofReal_mul_I_re _
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

private lemma integrable_cos (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    Integrable (fun p : V × V => Real.cos (v p.1 - v p.2)) (b.prod b) :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private lemma integrable_loss (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    Integrable (fun p : V × V => 1 - Real.cos (v p.1 - v p.2)) (b.prod b) :=
  (integrable_const (1 : ℝ)).sub (integrable_cos b v)

private lemma integrable_quartic (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    Integrable (fun p : V × V => (1 - Real.cos (v p.1 - v p.2)) ^ 2) (b.prod b) :=
  (integrable_const (4 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
    have h1 := Real.cos_le_one (v p.1 - v p.2)
    have h2 := Real.neg_one_le_cos (v p.1 - v p.2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)

lemma one_sub_keep (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    1 - keep b v = ∫ p : V × V, (1 - Real.cos (v p.1 - v p.2)) ∂(b.prod b) := by
  rw [keep_eq, integral_sub (integrable_const _) (integrable_cos b v)]
  simp

lemma keep_le_one (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) : keep b v ≤ 1 := by
  have h : 0 ≤ 1 - keep b v := by
    rw [one_sub_keep]
    exact integral_nonneg fun p => sub_nonneg.2 (Real.cos_le_one _)
  linarith

omit [BorelSpace V] [SecondCountableTopology V] in
lemma quartic_nonneg (b : Measure V) (v : StrongDual ℝ V) : 0 ≤ quartic b v :=
  integral_nonneg fun _ => sq_nonneg _

lemma keep_double (b : Measure V) [IsProbabilityMeasure b] (v : StrongDual ℝ V) :
    1 - keep b ((2 : ℝ) • v) = 4 * (1 - keep b v) - 2 * quartic b v := by
  rw [one_sub_keep, one_sub_keep, quartic, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_loss b v).const_mul _)
      ((integrable_quartic b v).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [← mul_sub, Real.cos_two_mul]
  ring

private lemma one_sub_cos_add (x y : ℝ) :
    1 - Real.cos (x + y) ≤ 2 * ((1 - Real.cos x) + (1 - Real.cos y)) := by
  rw [Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y,
    sq_nonneg (Real.sin x - Real.sin y), sq_nonneg (Real.cos x + Real.cos y - 2)]

lemma keep_split (b : Measure V) [IsProbabilityMeasure b] (v w : StrongDual ℝ V) :
    1 - keep b (v + w) ≤ 2 * ((1 - keep b v) + (1 - keep b w)) := by
  have i1 := integrable_loss b v
  have i2 := integrable_loss b w
  have i3 := integrable_loss b (v + w)
  rw [one_sub_keep, one_sub_keep, one_sub_keep, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_mono i3 ((i1.add i2).const_mul 2) fun p => ?_
  have h := one_sub_cos_add (v p.1 - v p.2) (w p.1 - w p.2)
  simp only [_root_.add_apply]
  rwa [show v p.1 + w p.1 - (v p.2 + w p.2) = v p.1 - v p.2 + (w p.1 - w p.2) by ring]

lemma quartic_split (b : Measure V) [IsProbabilityMeasure b] (v w : StrongDual ℝ V) :
    quartic b (v + w) ≤ 8 * (quartic b v + quartic b w) := by
  have i1 := integrable_quartic b v
  have i2 := integrable_quartic b w
  rw [quartic, quartic, quartic, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_mono (integrable_quartic b (v + w)) ((i1.add i2).const_mul 8) fun p => ?_
  have h := one_sub_cos_add (v p.1 - v p.2) (w p.1 - w p.2)
  have h0 := Real.cos_le_one (v p.1 - v p.2 + (w p.1 - w p.2))
  simp only [_root_.add_apply]
  rw [show v p.1 + w p.1 - (v p.2 + w p.2) = v p.1 - v p.2 + (w p.1 - w p.2) by ring]
  have h1 := pow_le_pow_left₀ (sub_nonneg.2 h0) h 2
  refine h1.trans ?_
  nlinarith [sq_nonneg ((1 - Real.cos (v p.1 - v p.2)) - (1 - Real.cos (w p.1 - w p.2)))]

/-- The factor recorded by a law in two directions and their sum. -/
def factorOf (b : Measure V) [IsProbabilityMeasure b] (v w : StrongDual ℝ V)
    (h0 : 0 < keep b v) (h1 : 0 < keep b w) (h2 : 0 < keep b (v + w)) : Factor where
  k u := keep b (![v, w, v + w] u)
  k₂ u := keep b ((2 : ℝ) • ![v, w, v + w] u)
  a u := quartic b (![v, w, v + w] u)
  pos := Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_succ.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩
  le_one _ := keep_le_one _ _
  le_one₂ _ := keep_le_one _ _
  nonneg _ := quartic_nonneg _ _
  double _ := keep_double _ _
  split := keep_split _ _ _
  split₄ := quartic_split _ _ _

lemma keep_conv (b c : Measure V) [IsProbabilityMeasure b] [IsProbabilityMeasure c]
    (v : StrongDual ℝ V) : keep (b ∗ c) v = keep b v * keep c v := by
  rw [keep, charFunDual_conv, norm_mul, mul_pow, keep, keep]

omit [SecondCountableTopology V] in
/-- The variance form of a Gaussian law. -/
lemma keep_gaussian (g : Measure V) [CompleteSpace V] [IsGaussian g] (v : StrongDual ℝ V) :
    keep g v = Real.exp (-Var[v; g]) := by
  rw [keep, IsGaussian.charFunDual_eq, integral_complex_ofReal, Complex.norm_exp,
    ← Real.exp_nat_mul]
  congr 1
  have h : (((∫ x, v x ∂g : ℝ) : ℂ) * Complex.I - (Var[v; g] : ℝ) / 2 : ℂ).re = -Var[v; g] / 2 := by
    simp [neg_div]
  rw [h]; push_cast; ring

omit [SecondCountableTopology V] in
lemma keep_gaussian_double (g : Measure V) [CompleteSpace V] [IsGaussian g] (v : StrongDual ℝ V) :
    keep g ((2 : ℝ) • v) = keep g v ^ 4 := by
  rw [keep_gaussian, keep_gaussian, ← Real.exp_nat_mul]
  congr 1
  have h : Var[((2 : ℝ) • v : StrongDual ℝ V); g] = 2 ^ 2 * Var[v; g] := by
    rw [← variance_const_mul]; rfl
  rw [h]; push_cast; ring

end Kpz.ModeExclusion
