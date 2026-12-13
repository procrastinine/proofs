import Kpz.Headline.TraceResponse
import Kpz.Profile.WaveMomentumTent

/-!
# Triangular tests on finite open chains

At a given time, the overlap of two translated intervals gives a bounded
test on the literal matrix traces of the chain. Its large-time limit agrees
with the limit obtained by integrating the thermodynamic transform against
a squared chord. This does not require a pointwise limit in momentum.
-/

noncomputable section

open Real Filter Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour.Certificate.Clock

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}
  {n : ℝ → ℕ} {v : ℝ}

/-- A triangular spatial average of the normalized trace on the interval
of sites from −n to n, at physical time N³. -/
def finiteTent (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (N x : ℝ) : ℝ :=
  (finiteTest q n (N^3) (fun y => (tent x (y/N^2) : ℂ))).re

theorem Thermodynamic.summable_ct (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (t : ℝ) : Summable (c t) := by
  refine Summable.of_norm_bounded (h.summable hd hh ht t) (fun y => ?_)
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

/-- The constant controlling the tests can depend on the observable but
is independent of time and volume. -/
theorem Thermodynamic.finite_test_bound (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → ∀ g : ℤ → ℂ, (∀ x, ‖g x‖ ≤ C) →
      ‖finiteTest q n (N^3) g - ∑' x : ℤ, g x * (c (N^3) x : ℂ)‖ < ε := by
  filter_upwards [h.finite_test hd hh hn ht (div_pos he hC)] with N hN
  intro n hn₀ g hg
  have hnorm : ‖(C:ℂ)‖ = C := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  have hu := hN n hn₀ (fun y => g y / (C:ℂ)) (fun y => by
    rw [norm_div, hnorm, div_le_iff₀ hC, one_mul]
    exact hg y)
  simp only [finiteTest, div_mul_eq_mul_div, ← Finset.sum_div, tsum_div_const,
    ← sub_div, norm_div, hnorm] at hu
  exact (div_lt_div_iff_of_pos_right hC).mp hu

theorem Thermodynamic.finite_tent (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (x : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n →
      |finiteTent q n N x - cosineIncrement (rescaled c N) x| < ε := by
  have hC : 0 < 1+|x| := by positivity
  filter_upwards [h.finite_test_bound hd hh hn ht hC he] with N hN
  intro n hn₀
  have hu := hN n hn₀ (fun y => (tent x (y/N^2) : ℂ)) (fun y => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (tent_bound _ _).trans (le_add_of_nonneg_left zero_le_one))
  have hr := (Complex.abs_re_le_norm _).trans_lt hu
  simp only [Complex.sub_re, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re] at hr
  unfold rescaled
  rw [cosine_series (h.summable_ct hd hh ht _)]
  exact hr

/-- The scaling test can be posed entirely in terms of finite matrices.
The radius can grow at any rate above the indicated linear bound in time. -/
theorem Thermodynamic.tent_limit (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (x : ℝ)
    (hn₀ : ∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) :
    Tendsto (fun N => finiteTent q (n N) N x) atTop (𝓝 v) ↔
      Tendsto (fun N => cosineIncrement (rescaled c N) x) atTop (𝓝 v) := by
  have he : Tendsto (fun N => dist (finiteTent q (n N) N x)
      (cosineIncrement (rescaled c N) x)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.finite_tent hd hh hn ht x hε,hn₀] with N hN h₀
    rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg,Real.dist_eq]
    exact hN _ h₀
  exact ⟨fun h' => h'.congr_dist he, fun h' => h'.congr_dist (by
    simpa only [dist_comm (finiteTent q _ _ _)] using he)⟩

end Kpz.Headline
