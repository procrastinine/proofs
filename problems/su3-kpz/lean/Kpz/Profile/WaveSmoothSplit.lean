module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Summing over unit intervals

For an integrable function, local bounds control the integral on
a finite interval. An integrable majorant after multiplication by
one plus the squared rapidity controls the complement.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Cut.Smear

variable {f g : ℝ → ℝ} {E : ℝ} {M : ℕ}

theorem sum_intervals (hg : Integrable g)
    (hb : ∀ a b : ℝ, -(M:ℝ) ≤ a → b ≤ M → b-a ≤ 1 →
      |∫ u in Icc a b, g u| ≤ E) :
    |∫ u in Icc (-(M:ℝ)) M, g u| ≤ 2*(M:ℝ)*E := by
  let a (j : ℕ) := -(M:ℝ)+j
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := 2*M)
    (fun _ _ => hg.intervalIntegrable)
  have h₀ : a 0 = -(M:ℝ) := by simp [a]
  have h₁ : a (2*M) = M := by unfold a; push_cast; ring
  rw [h₀,h₁,intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg M)),
    ← integral_Icc_eq_integral_Ioc] at hs
  rw [← hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => E) fun j hj => ?_).trans_eq ?_
  · have h : (j:ℝ)+1 ≤ 2*(M:ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hu : a j ≤ a (j+1) := by simp [a]
    rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc]
    exact hb _ _ (by simp [a]) (by unfold a; rw [Nat.cast_succ]; linarith)
      (by unfold a; rw [Nat.cast_succ]; linarith)
  simp

theorem window_and_tail (hM : 0 < (M:ℝ)) (hm : Measurable g)
    (hi : Integrable f) (hle : ∀ u, (1+u^2)*|g u| ≤ f u)
    (hb : ∀ a b : ℝ, -(M:ℝ) ≤ a → b ≤ M → b-a ≤ 1 →
      |∫ u in Icc a b, g u| ≤ E) :
    Integrable g ∧ |∫ u, g u| ≤ 2*(M:ℝ)*E+(M:ℝ)⁻¹^2*(∫ u, f u) := by
  have hh (u) : ‖g u‖ ≤ f u := by
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans (hle u)
  have hg := hi.mono' hm.aestronglyMeasurable (.of_forall hh)
  refine ⟨hg,?_⟩
  let I := Icc (-(M:ℝ)) M
  rw [← integral_add_compl (s := I) measurableSet_Icc hg]
  refine (abs_add_le _ _).trans (add_le_add (sum_intervals hg hb) ?_)
  rw [← Real.norm_eq_abs,← integral_const_mul]
  have hf := hi.const_mul ((M:ℝ)⁻¹^2)
  refine (norm_integral_le_of_norm_le hf.integrableOn ?_).trans
    (setIntegral_le_integral hf (.of_forall fun u =>
      mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans (hh u))))
  filter_upwards [ae_restrict_mem (s := Iᶜ) measurableSet_Icc.compl] with u hu
  have h : (M:ℝ) ≤ |u| := le_of_not_ge fun hu' => hu (abs_le.mp hu')
  have h' := pow_le_pow_left₀ hM.le h 2
  rw [sq_abs] at h'
  rw [Real.norm_eq_abs,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right (show (M:ℝ)^2 ≤ 1+u^2 by linarith)
    (abs_nonneg _)).trans (hle u))

end Kpz.Profile.Cut.Smear
