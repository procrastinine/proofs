import Kpz.ThermalFlow.MagnonSymbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic

/-!
# Order of the dispersion at zero momentum

Factoring the exchange energy with the sinc function gives an analytic
coefficient even at the origin. Each boost then adds one power of momentum.
The resulting Taylor coefficient detects the first nonzero flow.
-/

noncomputable section

open Finset Kpz.Fibre Kpz.ThermalHierarchy

namespace Kpz.Yangian.Magnon

variable {κ k : ℝ} {n : ℕ} {c : Flows}


private def base (κ k : ℝ) : ℝ := κ * Real.sinc (k/2)^2

private lemma base_mul (κ k : ℝ) : 2 * κ * (1 - Real.cos k) = k^2 * base κ k := by
  have hs : Real.sin (k/2) = k/2 * Real.sinc (k/2) := by
    by_cases h : k/2 = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have hc := Real.cos_two_mul_eq_one_sub (k/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  rw [hc,hs,base]
  ring

private lemma analytic_base (κ k : ℝ) : AnalyticAt ℝ (base κ) k := by
  unfold base
  rw [Real.sinc_eq_dslope]
  fun_prop

private def factor (κ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => -(base κ t)
  | n+1 => fun t => base κ t * (((n:ℝ)+2) * factor κ n t + t * deriv (factor κ n) t)

private lemma analytic_factor (κ : ℝ) (n : ℕ) (k : ℝ) :
    AnalyticAt ℝ (factor κ n) k := by
  induction n with
  | zero => rw [factor]; exact (analytic_base _ _).neg
  | succ n ih =>
    rw [factor]
    exact (analytic_base _ _).mul ((analyticAt_const.mul ih).add (analyticAt_id.mul ih.deriv))

private lemma factor_zero (κ : ℝ) (n : ℕ) :
    factor κ n 0 = -((n+1).factorial:ℝ) * κ^(n+1) := by
  induction n with
  | zero => simp [factor,base]
  | succ n ih =>
    rw [factor]
    dsimp only
    rw [ih,Nat.factorial_succ (n+1)]
    simp only [base,zero_div,Real.sinc_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

private lemma band_factor (κ : ℝ) (n : ℕ) (k : ℝ) :
    band κ n k = k^(n+2) * factor κ n k := by
  induction n generalizing k with
  | zero =>
    rw [band,factor]
    linear_combination -(base_mul κ k)
  | succ n ih =>
    have hd := (((hasDerivAt_id' k).fun_pow (n+2)).fun_mul
      (analytic_factor κ n k).differentiableAt.hasDerivAt).deriv
    rw [band,funext ih]
    dsimp only
    rw [hd,base_mul, factor]
    simp only [show n+2-1 = n+1 by omega,Nat.cast_add,Nat.cast_ofNat]
    ring

private def tail (κ : ℝ) (c : Flows) (r : ℕ) (k : ℝ) : ℝ :=
  ∑ n ∈ c.support, c n * k^(n-r) * factor κ n k

private lemma analytic_tail (κ : ℝ) (c : Flows) (r : ℕ) (k : ℝ) :
    AnalyticAt ℝ (tail κ c r) k := by
  unfold tail
  exact Finset.analyticAt_fun_sum _ fun n _ =>
    (analyticAt_const.mul (analyticAt_id.pow _)).mul (analytic_factor κ n k)

variable {r : ℕ}

private lemma dispersion_factor (κ : ℝ) (h : ∀ n ∈ c.support, r ≤ n) (k : ℝ) :
    dispersion κ c k = k^(r+2) * tail κ c r k := by
  rw [dispersion,tail,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [band_factor, show n + 2 = (r+2) + (n-r) by have := h n hn; omega, pow_add]
  ring

private lemma tail_zero (κ : ℝ) (h : ∀ n ∈ c.support, r ≤ n) :
    tail κ c r 0 = -((r+1).factorial:ℝ) * κ^(r+1) * c r := by
  rw [tail,sum_eq_single r]
  · rw [tsub_self,pow_zero,factor_zero]
    ring
  · intro n hn he
    rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (h n hn) (Ne.symm he)))]
    ring
  · intro hr
    rw [Finsupp.notMem_support_iff.mp hr]
    ring

/-- If the first potentially nonzero coefficient is indexed by r,
the dispersion has an analytic remainder after the term of order r+2. -/
theorem dispersion_taylor (κ : ℝ) (h : ∀ n ∈ c.support, r ≤ n) :
    ∃ R : ℝ → ℝ, (∀ k, AnalyticAt ℝ R k) ∧ ∀ k,
      dispersion κ c k =
        -((r+1).factorial:ℝ) * κ^(r+1) * c r * k^(r+2) + k^(r+3) * R k := by
  refine ⟨dslope (tail κ c r) 0,fun k => (analytic_tail _ _ _ k).dslope _,fun k => ?_⟩
  have he := sub_smul_dslope (tail κ c r) 0 k
  rw [sub_zero,smul_eq_mul,tail_zero κ h] at he
  rw [dispersion_factor κ h]
  linear_combination -(k^(r+2)) * he

theorem dispersion_deriv (κ : ℝ) (h : ∀ n ∈ c.support, r ≤ n) :
    iteratedDeriv (r+2) (dispersion κ c) 0 =
      ((r+2).factorial:ℝ) * (-((r+1).factorial:ℝ) * κ^(r+1) * c r) := by
  obtain ⟨_,_,hr⟩ := iteratedDeriv_mul_pow_sub_of_analytic
    (k:=r+2) (t:=0) (z₀:=(0:ℝ)) (R:=dispersion κ c)
    (analytic_tail κ c r) (fun k => by simpa using dispersion_factor κ h k)
  simpa [tail_zero κ h] using hr 0

/-- Exactly the exchange coefficient contributes to the curvature. -/
theorem curvature (κ : ℝ) (c : Flows) :
    deriv (deriv (dispersion κ c)) 0 = -2 * κ * c 0 := by
  have h := dispersion_deriv (c:=c) (r:=0) κ (fun _ _ => Nat.zero_le _)
  rw [show 0+2 = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

end Kpz.Yangian.Magnon
