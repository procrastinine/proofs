import Kpz.Profile.WaveFrequencySignal

/-!
# Higher time differences of the integrated current

Multiplying the spectral kernel by a power of the cosine departure
improves its small-time behavior. A trigonometric recurrence writes
the resulting signal in terms of shifted integrated currents. A
polynomial bound on the difference of two signals therefore remains
valid for every order.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

def differenceKernel (n : ℕ) (a t w : ℝ) :=
  (1-cos (w*t))^n * (kernT (a*t) w / 2)

def differenceSignal (μ : Measure ℝ) (n : ℕ) (a t : ℝ) :=
  ∫ w, differenceKernel n a t w ∂μ

lemma differenceKernel_measurable (n : ℕ) (a : ℝ) :
    Measurable (Function.uncurry (differenceKernel n a)) := by
  have hm : Measurable (fun z : ℝ × ℝ => kernT (a*z.1) z.2) := by
    unfold kernT
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (by fun_prop) (by fun_prop)
  have hf : Measurable (fun z : ℝ × ℝ => (1-cos (z.2*z.1))^n) := by fun_prop
  exact hf.mul (hm.div_const _)

lemma differenceSignal_measurable (μ : Measure ℝ) [SFinite μ] (n : ℕ) (a : ℝ) :
    Measurable (differenceSignal μ n a) :=
  (differenceKernel_measurable n a).stronglyMeasurable.integral_prod_right'.measurable

lemma differenceKernel_nonneg (n : ℕ) (a t w : ℝ) : 0 ≤ differenceKernel n a t w :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr (cos_le_one _)) _)
    (div_nonneg (kernT_nonneg _ _) (by norm_num))

lemma differenceKernel_le (n : ℕ) (a t w : ℝ) :
    differenceKernel n a t w ≤ 2^n * (kernT (a*t) w / 2) :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one _)) (by linarith [neg_one_le_cos (w*t)]) _)
    (div_nonneg (kernT_nonneg _ _) (by norm_num))

lemma differenceKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (a t : ℝ) :
    Integrable (differenceKernel n a t) μ := by
  refine ((Optical.finite_kernel (a*t)).div_const 2 |>.const_mul ((2:ℝ)^n)).mono' ?_ ?_
  · exact ((differenceKernel_measurable n a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact .of_forall fun w => by
    rw [Real.norm_of_nonneg (differenceKernel_nonneg _ _ _ _)]
    exact differenceKernel_le _ _ _ _

lemma differenceKernel_succ (n : ℕ) (a t w : ℝ) :
    differenceKernel (n+1) a t w =
      differenceKernel n 1 t w + differenceKernel n a t w -
        (differenceKernel n (a+1) t w + differenceKernel n (a-1) t w) / 2 := by
  simp only [differenceKernel,pow_succ,one_mul]
  by_cases hw : w = 0
  · simp only [hw,kernT,↓reduceIte,zero_mul,cos_zero]
    ring
  simp only [kernT,ite_eq_right hw,add_mul,sub_mul,one_mul,mul_add,mul_sub,cos_add,cos_sub]
  ring

lemma differenceSignal_zero (μ : Measure ℝ) (a t : ℝ) :
    differenceSignal μ 0 a t = signal μ (a*t) := by
  simp only [differenceSignal,differenceKernel,pow_zero,one_mul,integral_div,signal]

lemma differenceSignal_succ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (a t : ℝ) :
    differenceSignal μ (n+1) a t =
      differenceSignal μ n 1 t + differenceSignal μ n a t -
        (differenceSignal μ n (a+1) t + differenceSignal μ n (a-1) t)/2 := by
  have hi (b : ℝ) := differenceKernel_integrable μ n b t
  simp only [differenceSignal,differenceKernel_succ]
  rw [integral_sub ((hi 1).fun_add (hi a)) (((hi (a+1)).fun_add (hi (a-1))).div_const 2),
    integral_div,integral_add (hi 1) (hi a),integral_add (hi _) (hi _)]

private lemma combine {a b c d A B C D x : ℝ}
    (ha : |a| ≤ A*x) (hb : |b| ≤ B*x) (hc' : |c| ≤ C*x) (hd' : |d| ≤ D*x) :
    |a+b-(c+d)/2| ≤ (A+B+C+D)*x := by
  rw [abs_le] at ha hb hc' hd' ⊢
  constructor <;> linarith

/-- If the signals of two measures differ by at most `h(1+|t|)^m`, then their higher differences
satisfy the same bound up to a constant that does not depend on the measures. -/
theorem differenceSignal_close (m n : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h : ℝ}, 0 ≤ h →
      (∀ t : ℝ, |signal μ t - signal ν t| ≤ h*(1+|t|)^m) →
      ∀ t : ℝ, |differenceSignal μ n a t - differenceSignal ν n a t| ≤ C*(h*(1+|t|)^m) := by
  induction n generalizing a with
  | zero =>
    refine ⟨(1+|a|)^m,by positivity,fun μ ν _ _ h hh hs t => ?_⟩
    rw [differenceSignal_zero,differenceSignal_zero]
    refine (hs _).trans ?_
    have h₁ : 1+|a*t| ≤ (1+|a|)*(1+|t|) := by
      rw [abs_mul]; nlinarith [abs_nonneg a,abs_nonneg t]
    calc _ ≤ h*((1+|a|)*(1+|t|))^m := by gcongr
      _ = _ := by rw [mul_pow]; ring
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih 1
    obtain ⟨B,hB,hb⟩ := ih a
    obtain ⟨C,hC,hc⟩ := ih (a+1)
    obtain ⟨D,hD,hd⟩ := ih (a-1)
    refine ⟨A+B+C+D,by positivity,fun μ ν _ _ h hh hs t => ?_⟩
    rw [differenceSignal_succ,differenceSignal_succ]
    convert combine (ha μ ν hh hs t) (hb μ ν hh hs t) (hc μ ν hh hs t) (hd μ ν hh hs t)
      using 2
    ring

end Frequency
end Kpz.Profile
