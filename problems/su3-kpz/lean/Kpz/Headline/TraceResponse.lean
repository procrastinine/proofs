import Kpz.Headline.TraceFinite

/-!
# Uniform finite-chain approximation of a rescaled response

For the open chain, take the cosine transform of the finite matrix traces.
When its radius is at least 128 times the physical time, the uniform error
over all momenta tends to zero. No regularity of a limiting curve is required.
-/

noncomputable section

open Real Filter Matrix
open scoped Topology

namespace Kpz.Headline

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}

/-- The real part of the spatial cosine transform at momentum k/N² and time N³,
using precisely the open chain of radius n. -/
def finiteRescaled (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (N k : ℝ) : ℝ :=
  (finiteTest q n (N^3) (fun x => (cos (k/N^2*x) : ℂ))).re

/-- Uniform approximation against linearly growing tests, even when the radius and
the test function are chosen after fixing the time. -/
theorem Thermodynamic.finite_test_linear (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → ∀ g : ℤ → ℂ, (∀ x, ‖g x‖ ≤ 1+|(x:ℝ)|) →
      ‖finiteTest q n (N^3) g - ∑' x : ℤ, g x * (c (N^3) x : ℂ)‖ < ε := by
  have : NeZero d := ⟨by omega⟩
  rw [h.unique (thermodynamic_ct hh)]
  obtain ⟨A, hA, hbound⟩ := finiteTest_error hh hn ht
  have hlim : Tendsto (fun N : ℝ => A * exp (-(N^3))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0))).const_mul A
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim.eventually (gt_mem_nhds he)] with N hN hε
  intro n hNn g hg
  have ht₀ : 1 ≤ N^3 := one_le_pow₀ hN
  have hn₀ : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  refine (hbound n (N^3) hn₀ (by linarith) hNn g hg).trans_lt ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hA) hε

/-- Bounded tests are included without any regularity requirements. -/
theorem Thermodynamic.finite_test (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → ∀ g : ℤ → ℂ, (∀ x, ‖g x‖ ≤ 1) →
      ‖finiteTest q n (N^3) g - ∑' x : ℤ, g x * (c (N^3) x : ℂ)‖ < ε := by
  filter_upwards [h.finite_test_linear hd hh hn ht he] with N hN
  exact fun n hn₀ g hg => hN n hn₀ g (fun x => (hg x).trans (le_add_of_nonneg_right (abs_nonneg _)))

/-- The thermodynamic transform is approximated uniformly over all momenta. -/
theorem Thermodynamic.finite_rescaled (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → ∀ k : ℝ,
      |finiteRescaled q n N k - rescaled c N k| < ε := by
  filter_upwards [h.finite_test hd hh hn ht he] with N hN
  intro n hNn k
  have htest := hN n hNn (fun x => (cos (k/N^2*x) : ℂ)) (fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_cos_le_one _)
  have hreal := (Complex.abs_re_le_norm _).trans_lt htest
  simp only [Complex.sub_re, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re] at hreal
  exact hreal

end Kpz.Headline

