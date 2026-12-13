import Kpz.Profile.JetSize

/-!
# Poisson kernel of the strip

At the middle of the strip, the harmonic measure of each edge has
density (2 cosh πx)⁻¹. The integral, symmetry and convolution
pairing below are for Lebesgue measure on the rapidity axis.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}


open scoped Topology

def strip (x : ℝ) := (2 * Real.cosh (π*x))⁻¹

lemma strip_pos (x : ℝ) : 0 < strip x :=
  inv_pos.mpr (mul_pos (by norm_num) (cosh_pos _))

lemma strip_symm (x y : ℝ) : strip (x-y) = strip (y-x) := by
  rw [strip, strip, ← Real.cosh_neg, ← mul_neg, neg_sub]

lemma strip_le (x : ℝ) : strip x ≤ 1/(1+|x|)^2 := by
  have h : 1+|x| ≤ Real.exp (π*|x|/2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [abs_nonneg x, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (abs_nonneg x)]
  have h' : (1+|x|)^2 ≤ Real.exp (π*|x|) := by
    convert pow_le_pow_left₀ (by positivity) h 2 using 1
    rw [sq,← Real.exp_add]
    ring_nf
  unfold strip
  rw [← one_div]
  refine one_div_le_one_div_of_le (by positivity) (h'.trans ?_)
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-(π*x))]
  · rw [abs_of_nonpos hx,mul_neg]
    linarith [Real.exp_pos (π*x)]

lemma strip_measurable : Measurable strip := by unfold strip; fun_prop

lemma strip_integrable : Integrable strip :=
  (cauchy_kernel (show (0:ℝ) < 1 by norm_num)).1.mono' strip_measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (strip_pos _)]; exact strip_le _)

lemma strip_mass : (∫ x, strip x) = 1/2 := by
  let F : ℝ → ℝ := fun x => Real.arctan (Real.exp (π*x)) / π
  have h (x : ℝ) : HasDerivAt F (strip x) x := by
    have e := ((hasDerivAt_id' x).const_mul π).exp
    refine (((Real.hasDerivAt_arctan _).comp x e).div_const π).congr_deriv ?_
    simp only [strip, Real.cosh_eq, Real.exp_neg]
    have h0 := Real.exp_pos (π*x)
    field_simp
    ring
  have hf : Tendsto F atTop (𝓝 (1/2)) := by
    have he := Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop pi_pos : Tendsto (fun t : ℝ => π*t) atTop atTop)
    convert ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp he).div_const π using 2
    · rfl
    · field_simp
  have hg : Tendsto F atBot (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot pi_pos : Tendsto (fun t : ℝ => π*t) atBot atBot)
    simpa [F,Function.comp_def] using
      (((Real.continuous_arctan.tendsto _).comp he).div_const π)
  rw [integral_of_hasDerivAt_of_tendsto h strip_integrable hg hf, sub_zero]


lemma shifted_integral (x : ℝ) :
    (∫ y, strip (x-y)) = 1/2 := (integral_sub_left_eq_self strip volume x).trans strip_mass

lemma shifted_integrable (x : ℝ) : Integrable (fun y => strip (x-y)) :=
  (integrable_comp_sub_left strip x).mpr strip_integrable

def extend (f : ℝ → ℝ) (x : ℝ) := ∫ y, strip (x-y) * f y

lemma extend_measurable {f : ℝ → ℝ} (hf : Measurable f) : Measurable (extend f) :=
  ((show Measurable (Function.uncurry (fun x y => strip (x-y) * f y)) from
    (strip_measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable

lemma extend_integrand {f : ℝ → ℝ} {A : ℝ} (hf : Measurable f) (ha : ∀ y, |f y| ≤ A)
    (x : ℝ) : Integrable (fun y => strip (x-y) * f y) :=
  integrable_weighted_at (shifted_integrable x) (g := fun _ : Unit => f)
    (fun _ => hf) (fun _ => ha) ()

lemma extend_abs {f : ℝ → ℝ} {A : ℝ} (ha : ∀ y, |f y| ≤ A) (x : ℝ) :
    |extend f x| ≤ A / 2 := by
  rw [extend, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((shifted_integrable x).mul_const A)
    (.of_forall fun y => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (strip_pos _)]
    exact mul_le_mul_of_nonneg_left (ha _) (strip_pos _).le
  · rw [integral_mul_const,shifted_integral]; ring

lemma kernel_integrable {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun r : ℝ × ℝ => g r.1 * strip (r.1-r.2)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun r : ℝ × ℝ => g r.1 * strip (r.1-r.2))
      (volume.prod volume) := hg.aestronglyMeasurable.comp_fst.mul
    (strip_measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  constructor
  · exact .of_forall fun x => (shifted_integrable x).const_mul (g x)
  · simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (strip_pos _),integral_const_mul,
      shifted_integral]
    exact hg.abs.mul_const _

lemma extend_integrable {g : ℝ → ℝ} (hg : Integrable g) : Integrable (extend g) := by
  convert (kernel_integrable hg).integral_prod_right using 1
  funext x
  unfold extend
  exact integral_congr_ae (.of_forall fun y => by dsimp; rw [strip_symm,mul_comm])

theorem pairing {g f : ℝ → ℝ} {A : ℝ} (hg : Integrable g)
    (hf : Measurable f) (ha : ∀ y, |f y| ≤ A) :
    (∫ x, g x * extend f x) = ∫ y, extend g y * f y := by
  have hi : Integrable (Function.uncurry (fun x y => g x * strip (x-y) * f y))
      (volume.prod volume) :=
    integrable_weighted_at (kernel_integrable hg)
      (g := fun (_ : Unit) (r : ℝ × ℝ) => f r.2)
      (fun _ => hf.comp measurable_snd) (fun _ r => ha r.2) ()
  have he := integral_integral_swap hi
  simp_rw [integral_mul_const] at he
  conv_rhs at he =>
    enter [2,y,1,2,x]
    rw [strip_symm, mul_comm]
  simp_rw [mul_assoc,integral_const_mul] at he
  exact he

end Kpz.Profile.Cut.Jet
