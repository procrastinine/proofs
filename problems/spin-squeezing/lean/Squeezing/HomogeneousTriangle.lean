module

public import Squeezing.HomogeneousFourier
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Averaging over positive times

The triangular density on the unit interval gives a nonnegative mean
for every cosine with zero phase offset. Thus a waiting-time bound
only needs lower bounds on frequencies with nonzero target offset.
-/

noncomputable section
namespace Squeezing.Homogeneous

open MeasureTheory

def triangle (f : ℝ → ℝ) := ∫ u in (0:ℝ)..1, 2*(1-u)*f u

theorem triangle_one : triangle (fun _ => 1) = 1 := by
  have hh (u : ℝ) : HasDerivAt (fun x => 2*x - x^2) (2*(1-u)*1) u := by
    convert ((hasDerivAt_id' u).const_mul (2:ℝ)).sub ((hasDerivAt_id' u).pow 2) using 1
    ring
  rw [triangle,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x)
    ((by fun_prop : Continuous (fun u : ℝ => 2*(1-u)*1)).intervalIntegrable _ _)]
  norm_num

theorem triangle_mul (a : ℝ) (f : ℝ → ℝ) :
    triangle (fun u => a*f u) = a*triangle f := by
  simp only [triangle,mul_left_comm (2*(1-_)) a,intervalIntegral.integral_const_mul]

theorem triangle_const (a : ℝ) : triangle (fun _ => a) = a := by
  simpa only [mul_one,triangle_one] using triangle_mul a (fun _ => 1)

theorem triangle_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (h : ∀ i, Continuous (f i)) :
    triangle (fun u => ∑ i, f i u) = ∑ i, triangle (f i) := by
  simp only [triangle,Finset.mul_sum]
  apply intervalIntegral.integral_finsetSum
  intro i _
  exact ((by fun_prop : Continuous (fun u : ℝ => 2*(1-u))).mul (h i)).intervalIntegrable _ _

theorem triangle_le {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (h : ∀ u ∈ Set.Ioo (0:ℝ) 1, f u ≤ C) : triangle f ≤ C := by
  apply le_trans _ (triangle_const C).le
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
  · exact (show Continuous (fun u : ℝ => 2*(1-u)*f u) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun u : ℝ => 2*(1-u)*C) by fun_prop).intervalIntegrable _ _
  intro u hu
  exact mul_le_mul_of_nonneg_left (h u hu) (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2.le))

theorem triangle_hit {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (h : C < triangle f) : ∃ u ∈ Set.Ioo (0:ℝ) 1, C < f u := by
  by_contra! hc
  exact h.not_ge (triangle_le hf hc)

def response (v x : ℝ) := triangle (fun u => Real.cos (u*v-x))

theorem response_zero (x : ℝ) : response 0 x = Real.cos x := by
  simp only [response,mul_zero,zero_sub,Real.cos_neg,triangle_const]

theorem response_eq {v : ℝ} (hv : v ≠ 0) (x : ℝ) :
    response v x = 2*((Real.cos x - Real.cos (v-x))/v^2 + Real.sin x/v) := by
  let F u := 2*((1-u)*Real.sin (u*v-x)/v-Real.cos (u*v-x)/v^2)
  have hh (u : ℝ) : HasDerivAt F (2*(1-u)*Real.cos (u*v-x)) u := by
    have h₁ := ((hasDerivAt_id' u).mul_const v).sub_const x
    have h₂ := (((hasDerivAt_id' u).const_sub 1).mul h₁.sin).div_const v
    convert (h₂.sub (h₁.cos.div_const (v^2))).const_mul (2:ℝ) using 1
    field_simp
    ring
  rw [response,triangle,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh u)
    ((by fun_prop : Continuous (fun u => 2*(1-u)*Real.cos (u*v-x))).intervalIntegrable _ _)]
  simp only [F,one_mul,sub_self,zero_mul,sub_zero,zero_sub,Real.cos_neg,Real.sin_neg]
  ring

theorem response_nonneg (v : ℝ) : 0 ≤ response v 0 := by
  by_cases hv : v = 0
  · rw [hv,response_zero,Real.cos_zero]
    exact zero_le_one
  rw [response_eq hv,Real.cos_zero,Real.sin_zero,zero_div,add_zero,sub_zero]
  exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))

theorem response_bound {v : ℝ} (hv : 2 ≤ |v|) (x : ℝ) : |response v x| ≤ 4/|v| := by
  have hp : 0 < |v| := lt_of_lt_of_le (by norm_num) hv
  have hn := abs_pos.mp hp
  have hi := (abs_sub _ _).trans (add_le_add (Real.abs_cos_le_one x) (Real.abs_cos_le_one (v-x)))
  rw [response_eq hn,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : 0 ≤ (2:ℝ))).trans
  rw [abs_div,abs_div,abs_pow]
  have h₁ : |Real.cos x - Real.cos (v-x)|/|v|^2 ≤ 1/|v| := by
    rw [sq,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_one hp).mpr (by linarith only [hi,hv])) hp.le
  have h₂ := div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hp.le
  linear_combination 2*h₁ + 2*h₂

end Squeezing.Homogeneous
