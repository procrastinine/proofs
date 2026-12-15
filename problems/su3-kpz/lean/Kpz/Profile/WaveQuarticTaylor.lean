module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Taylor estimates for even functions

The change from the origin to the edge of a small interval and a
bound on the fourth derivative already control the second derivative
at zero. We will apply this observation to differences of successive
measurements.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Kpz.Profile.Quartic

variable {f : ℝ → ℝ} {r C : ℝ}

private lemma even_taylor_formula (he : Function.Even f) (hd : ContDiff ℝ 4 f)
    {x : ℝ} (hx : x ≠ 0) :
    taylorWithinEval f 3 (uIcc 0 x) 0 x = f 0 + iteratedDeriv 2 f 0 * x^2 / 2 := by
  have hn : (fun x => f (-x)) = f := funext he
  have h₁ : iteratedDeriv 1 f 0 = 0 := by
    have h := iteratedDeriv_comp_neg 1 f 0
    rw [hn,neg_zero,smul_eq_mul] at h
    linarith
  have h₃ : iteratedDeriv 3 f 0 = 0 := by
    have h := iteratedDeriv_comp_neg 3 f 0
    rw [hn,neg_zero,smul_eq_mul] at h
    linarith
  have hi (j : ℕ) (hj : j ≤ 4) :
      iteratedDerivWithin j f (uIcc 0 x) 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
      (hd.contDiffAt.of_le (by exact_mod_cast hj)) left_mem_uIcc
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ,hi,smul_eq_mul,Nat.factorial,h₁,h₃]
  ring

lemma even_taylor (he : Function.Even f) (hd : ContDiff ℝ 4 f)
    (hb : ∀ x, |x| ≤ r → |iteratedDeriv 4 f x| ≤ C)
    {x : ℝ} (hx : |x| ≤ r) :
    |f x - f 0 - iteratedDeriv 2 f 0 * x^2 / 2| ≤ C * |x|^4 / 24 := by
  by_cases h : x = 0
  · simp [h]
  obtain ⟨t,ht,ht'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    (Ne.symm h) (hd.contDiffOn.of_le (by norm_cast))
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have hl : |t| ≤ r := by
    rw [abs_le]
    exact ⟨(le_min (by linarith) (abs_le.mp hx).1).trans ht.1.le,
      ht.2.le.trans (max_le hr (abs_le.mp hx).2)⟩
  rw [even_taylor_formula he hd h,sub_zero] at ht'
  rw [show f x - f 0 - iteratedDeriv 2 f 0 * x^2 / 2 =
    f x - (f 0 + iteratedDeriv 2 f 0 * x^2 / 2) by ring,ht']
  norm_num [abs_div,abs_mul,abs_pow,Nat.factorial]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb t hl) (by positivity)) (by norm_num)

lemma bounded_taylor (he : Function.Even f) (hd : ContDiff ℝ 4 f)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |x| ≤ 1 →
      |f x - f 0 - iteratedDeriv 2 f 0 * x^2 / 2| ≤ B * |x|^(2+c) := by
  have hd₄ : Continuous (iteratedDeriv 4 f) :=
    hd.continuous_iteratedDeriv 4 (by norm_cast)
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image
    (hd₄.abs.continuousOn (s := Icc (-1) 1))
  have hb (x : ℝ) (hx : |x| ≤ 1) : |iteratedDeriv 4 f x| ≤ M :=
    hM (mem_image_of_mem _ (abs_le.mp hx))
  have hm : 0 ≤ M := (abs_nonneg _).trans (hb 0 (by norm_num))
  refine ⟨M/24,by positivity,fun x hx => ?_⟩
  apply (even_taylor he hd hb hx).trans
  have hp := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx
    (show 0 ≤ 2+c by linarith) (show 2+c ≤ (4:ℕ) by norm_num; linarith)
  rw [Real.rpow_natCast] at hp
  linarith only [mul_le_mul_of_nonneg_left hp hm]

end Kpz.Profile.Quartic
