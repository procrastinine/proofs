module

public import Quench.Bethe.Dressing
public import Quench.Rapidities.Bare

/-!
# The derivative of the resolvent applied to the counting staircase
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


variable {P : ℝ → ℝ} {n : ℕ}

private theorem shift_smoothing_zero (hp : Integrable P) (x : ℝ) :
    Tendsto (fun y => smoothing P (x-y)) atTop (𝓝 0) := by
  have ht : ∀ z : ℝ, Tendsto (fun y => x-y-z) atTop atBot := by
    intro z
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop (x-z-b)] with y hy
    linarith
  have hr := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (F := fun y z => density (x-y-z)*P z) (f := fun _ => (0:ℝ))
    (fun z => 1/2 * ‖P z‖)
    (.of_forall fun y => (smoothing_row hp (x-y)).aestronglyMeasurable)
    (.of_forall fun y => .of_forall fun z => norm_product (density_norm _) le_rfl)
    (hp.norm.const_mul _)
    (.of_forall fun z => by
      simpa only [Function.comp_def,zero_mul] using (density_bot.comp (ht z)).mul_const (P z))
  simpa [smoothing] using hr

theorem reflected_deriv (hp : Integrable P) (x y : ℝ) :
    HasDerivAt (fun t => smoothing P (x-t)) (-deriv (smoothing P) (x-y)) y := by
  simpa only [Function.comp_def,mul_neg,mul_one] using
    ((smoothing_diff hp (x-y)).hasDerivAt.comp y ((hasDerivAt_id' y).const_sub x))

theorem shifted_slope_mass (hp : Integrable P) (x : ℝ) :
    (∫ y, deriv (smoothing P) (x-y)) = 0 := by
  have ht := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t => smoothing P (x-t)) (u' := fun y => -deriv (smoothing P) (x-y))
    (v := fun _ => (1:ℝ)) (v' := fun _ => 0)
    (fun y _ => reflected_deriv hp x y) (fun y _ => hasDerivAt_const y _)
    (by simp [Pi.mul_def]) (by simpa [Pi.mul_def] using
      ((smoothing_deriv_integrable hp).comp_sub_left x).neg)
    (by simpa [Pi.mul_def] using (smoothing_integrable hp).comp_sub_left x)
  simpa only [mul_zero,mul_one,integral_zero, integral_neg,neg_neg] using ht.symm

theorem dressed_count (hp : Integrable P) (u : Fin n → ℝ) (x : ℝ) :
    (∫ y, deriv (smoothing P) (x-y) * count u y) = ∑ j, smoothing P (x-u j) := by
  let f := fun y => deriv (smoothing P) (x-y)
  let b := fun j : Fin n => (Ici (u j)).indicator f
  have hf : Integrable f := (smoothing_deriv_integrable hp).comp_sub_left _
  have hi (j : Fin n) : Integrable (b j) := hf.indicator measurableSet_Ici
  have he (y : ℝ) : deriv (smoothing P) (x-y) * count u y =
      (∑ j, b j y) - f y * ((n:ℝ)/2) := by
    rw [count,mul_sub,Finset.mul_sum]
    exact congrArg (· - f y * _) (sum_congr rfl fun j _ => by
      by_cases h : u j ≤ y <;> simp [f,b,h])
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum _ (fun j _ => hi j)) (hf.mul_const _),
    integral_mul_const,show (∫ y, f y) = 0 from shifted_slope_mass hp x,zero_mul,sub_zero,
    integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := u j)
    (fun y _ => reflected_deriv hp x y) hf.neg.integrableOn (shift_smoothing_zero hp x)
  rw [integral_neg,zero_sub,neg_inj] at h
  unfold b
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  exact h

end Quench.Bethe
end
