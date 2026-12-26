import Kpz.ThermalTransport.CurrentVariance

/-!
# Comparing the logarithmic and arithmetic means of Gibbs weights

At energy difference ω the ratio is tanh(βω/2)/(βω/2). The error has
a linear bound for large frequencies and a quadratic bound for small
ones. Both bounds are relative to the logarithmic mean.
-/

noncomputable section

open Real MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

private lemma from_zero {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x)
    (hf : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hf t (interior_subset ht))
    Set.self_mem_Ici hx hx

lemma sinh_upper {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  have hd (t : ℝ) : HasDerivAt (fun x => x*cosh x - sinh x) (t*sinh t) t := by
    refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv ?_
    ring
  have h := from_zero hd (fun t ht => mul_nonneg ht (sinh_nonneg_iff.mpr ht)) hx
  simpa using h

lemma sinh_lower {x : ℝ} (hx : 0 ≤ x) :
    x*cosh x ≤ (1+x^2/3)*sinh x := by
  have hd (t : ℝ) : HasDerivAt (fun x => (1+x^2/3)*sinh x - x*cosh x)
      (t/3*(t*cosh t-sinh t)) t := by
    refine ((((hasDerivAt_pow 2 t).div_const 3 |>.const_add 1).fun_mul (hasDerivAt_sinh t)).sub
      ((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t))).congr_deriv ?_
    norm_num
    ring
  have h := from_zero hd (fun t ht => mul_nonneg (by positivity) (sub_nonneg.mpr (sinh_upper ht))) hx
  simpa using h

def ratio (x : ℝ) := if x = 0 then 1 else tanh x / x

@[simp] lemma ratio_zero : ratio 0 = 1 := by simp [ratio]

lemma ratio_abs (x : ℝ) : ratio |x| = ratio x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  simp [ratio,tanh_neg]

lemma ratio_mul (x : ℝ) : ratio x * x = tanh x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [ratio,ite_eq_right hx,div_mul_cancel₀ _ hx]

lemma ratio_bound (x : ℝ) :
    0 ≤ ratio x ∧ ratio x ≤ 1 ∧
    1-ratio x ≤ |x| *ratio x ∧ 1-ratio x ≤ x^2/3*ratio x := by
  rw [← ratio_abs x,← sq_abs]
  generalize he : |x| = y
  have hy : 0 ≤ y := he ▸ abs_nonneg _
  rcases hy.eq_or_lt with e|h
  · simp [← e]
  have hc := cosh_pos y
  have hl : y*cosh y ≤ (1+y)*sinh y := by
    have ha := Real.add_one_le_exp (2*y)
    have hb := mul_le_mul_of_nonneg_right ha (exp_pos (-y)).le
    rw [← exp_add,show 2*y + -y = y by ring] at hb
    rw [sinh_eq,cosh_eq]
    linarith
  rw [ratio,ite_eq_right h.ne',tanh_eq_sinh_div_cosh]
  refine ⟨div_nonneg (div_nonneg (sinh_nonneg_iff.mpr hy) hc.le) hy,?_,?_,?_⟩
  · rw [div_le_iff₀ h,one_mul,div_le_iff₀ hc]
    exact sinh_upper hy
  · field_simp
    linarith
  · field_simp
    linarith [sinh_lower hy]

lemma ratio_continuous : Continuous ratio := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,ratio_zero]
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with y hy
    obtain ⟨_,ha,hb,_⟩ := ratio_bound y
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ha)]
    apply lt_of_le_of_lt (hb.trans (mul_le_of_le_one_right (abs_nonneg _) ha))
    simpa [Metric.mem_ball,Real.dist_eq] using hy
  have ht : ContinuousAt (fun y => sinh y / cosh y / y) x :=
    (continuous_sinh.continuousAt.div continuous_cosh.continuousAt
      (cosh_pos x).ne').div continuousAt_id hx
  exact ht.congr (by filter_upwards [eventually_ne_nhds hx] with y hy
                     simp [ratio,hy,tanh_eq_sinh_div_cosh])

def kubo (β ω : ℝ) := ratio (β*ω/2)

/-- The multiplier in the frequency sum rule. -/
def oscillator (β ω : ℝ) := 2*ω*tanh (β*ω/2)

lemma oscillator_eq (β ω : ℝ) : oscillator β ω = β*ω^2*kubo β ω := by
  rw [oscillator,kubo,← ratio_mul]
  ring

lemma kubo_continuous (β : ℝ) : Continuous (kubo β) :=
  ratio_continuous.comp (by fun_prop : Continuous fun ω : ℝ => β*ω/2)

lemma oscillator_continuous (β : ℝ) : Continuous (oscillator β) := by
  simp_rw [funext (oscillator_eq β)]
  exact (continuous_const.mul (continuous_id.pow 2)).mul (kubo_continuous β)

lemma kubo_mem (β ω : ℝ) : kubo β ω ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(ratio_bound _).1,(ratio_bound _).2.1⟩

lemma population_difference (β a b : ℝ) :
    (exp (-(β*a)) + exp (-(β*b))) * tanh (β*(b-a)/2) = exp (-(β*a)) - exp (-(β*b)) := by
  let m := -(β*(b+a)/2)
  let x := β*(b-a)/2
  have e₁ : -(β*a) = m+x := by unfold m x; ring
  have e₂ : -(β*b) = m+(-x) := by unfold m x; ring
  rw [e₁,e₂,exp_add,exp_add,tanh_eq,← mul_add,← mul_sub]
  change exp m * (exp x + exp (-x)) * ((exp x - exp (-x))/(exp x + exp (-x))) = _
  field_simp

end Kpz.ThermalTransport.SumRule
