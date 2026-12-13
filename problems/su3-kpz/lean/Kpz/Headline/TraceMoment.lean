import Kpz.Headline.TraceTent
import Kpz.Headline.Moment
import Kpz.Setting.Reflect

/-!
# Shifted first moments of the open chain

Reflection about the central site turns the triangular average plus
the first moment into a single shifted moment. The linear growth of
its weight is compatible with the finite-volume error estimate.
-/

noncomputable section

open Real Filter Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour.Certificate.Clock

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}
  {n : ℝ → ℕ} {v : ℝ}

/-- The first moment measured from x in units of N² sites. -/
def finiteMoment (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (N x : ℝ) : ℝ :=
  (finiteTest q n (N^3) (fun y => ((|x-y/N^2| : ℝ) : ℂ))).re

theorem Thermodynamic.even (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (t : ℝ) : Function.Even (c t) := by
  have : NeZero d := ⟨by omega⟩
  rw [h.unique (thermodynamic_ct hh)]
  exact Kpz.Setting.ct_even t

theorem Thermodynamic.summable_first (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (N : ℝ) :
    Summable (fun y : ℤ => |(y:ℝ)/N^2| * c (N^3) y) := by
  refine Summable.of_norm_bounded ((h.summable hd hh ht (N^3)).mul_left |(N^2)⁻¹|)
    (fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_abs,div_eq_mul_inv,abs_mul,mul_comm |(y:ℝ)|,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|(y:ℝ)|-1),sq_abs (y:ℝ)]) (abs_nonneg _))
    (abs_nonneg _)

theorem Thermodynamic.summable_offset (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (N x : ℝ) :
    Summable (fun y : ℤ => |x-(y:ℝ)/N^2| * c (N^3) y) := by
  refine Summable.of_norm_bounded
    (((h.summable_ct hd hh ht (N^3)).norm.mul_left |x|).add
      (h.summable_first hd hh ht N).norm) (fun y => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)

/-- The two terms of the height are exactly the shifted spatial moment. -/
theorem Thermodynamic.height_eq (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (ht : trace q = 0) (N x : ℝ) :
    height c N x = ∑' y : ℤ, |x-(y:ℝ)/N^2| * c (N^3) y := by
  have hs := h.summable_ct hd hh ht (N^3)
  have he := h.even hd hh (N^3)
  let F (y : ℤ) := |x-(y:ℝ)/N^2| * c (N^3) y
  have hi : Summable F := h.summable_offset hd hh ht N x
  have hj : Summable fun y : ℤ => tent x (y/N^2) * c (N^3) y := by
    refine Summable.of_norm_bounded (hs.norm.mul_left |x|) (fun y => ?_)
    rw [norm_mul,Real.norm_eq_abs (tent _ _)]
    exact mul_le_mul_of_nonneg_right (tent_bound _ _) (norm_nonneg _)
  have hneg : Summable (fun y : ℤ => F (-y)) := (Equiv.neg ℤ).summable_iff.mpr hi
  have hav : ∑' y : ℤ, (F (-y) + F y) / 2 = ∑' y : ℤ, F y := by
    rw [tsum_div_const,hneg.tsum_add hi]
    have hf : (∑' y : ℤ, F (-y)) = ∑' y : ℤ, F y := (Equiv.neg ℤ).tsum_eq F
    rw [hf]
    ring
  unfold height firstHeight rescaled
  rw [cosine_series hs, ← (h.summable_first hd hh ht N).tsum_add hj]
  refine Eq.trans ?_ hav
  refine tsum_congr fun y => ?_
  simp only [F, Int.cast_neg, neg_div, sub_neg_eq_add, he y, ← tent_abs]
  ring

/-- Both observations, including the observation at zero, can be made
on the same finite chain. The bound is uniform over bounded offsets. -/
theorem Thermodynamic.finite_moment (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) {K ε : ℝ} (hK : 0 ≤ K) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → ∀ x : ℝ, |x| ≤ K →
      |finiteMoment q n N x - height c N x| < ε := by
  let B := 1+K
  have hB : 0 < B := by unfold B; positivity
  have hnorm : ‖(B:ℂ)‖ = B := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
  filter_upwards [h.finite_test_linear hd hh hn ht (div_pos he hB),
    eventually_ge_atTop (1:ℝ)] with N hN h₁
  intro n hn₀ x hx
  let g (y : ℤ) := ((|x-(y:ℝ)/N^2| : ℝ) : ℂ)
  have hg (y : ℤ) : ‖g y / (B:ℂ)‖ ≤ 1+|(y:ℝ)| := by
    unfold g
    rw [norm_div,hnorm,Complex.norm_real,Real.norm_eq_abs,abs_abs,div_le_iff₀ hB]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_nonneg (sq_nonneg N)]
    have hu := div_le_self (abs_nonneg (y:ℝ)) (one_le_pow₀ h₁ (n:=2))
    unfold B
    nlinarith [abs_nonneg (y:ℝ)]
  have hu := hN n hn₀ (fun y => g y / (B:ℂ)) hg
  simp only [finiteTest,div_mul_eq_mul_div,← Finset.sum_div,tsum_div_const,
    ← sub_div,norm_div,hnorm] at hu
  have hr := (Complex.abs_re_le_norm _).trans_lt ((div_lt_div_iff_of_pos_right hB).mp hu)
  simp only [g,Complex.sub_re,← Complex.ofReal_mul,← Complex.ofReal_tsum,Complex.ofReal_re] at hr
  rw [h.height_eq hd hh ht]
  exact hr

theorem Thermodynamic.moment_limit (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (x : ℝ)
    (hn₀ : ∀ᶠ N : ℝ in atTop, 128*N^3 ≤ n N) :
    Tendsto (fun N => finiteMoment q (n N) N x) atTop (𝓝 v) ↔
      Tendsto (fun N => height c N x) atTop (𝓝 v) := by
  have he : Tendsto (fun N => dist (finiteMoment q (n N) N x)
      (height c N x)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.finite_moment hd hh hn ht (abs_nonneg x) hε,hn₀] with N hN h₀
    rw [dist_zero_right,Real.norm_of_nonneg dist_nonneg,Real.dist_eq]
    exact hN _ h₀ x le_rfl
  exact ⟨fun h' => h'.congr_dist he, fun h' => h'.congr_dist (by
    simpa only [dist_comm (finiteMoment q _ _ _)] using he)⟩

end Kpz.Headline
