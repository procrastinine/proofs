module

public import Quench.Response.LatticeEndpoint

/-!
# Removing the spatial window on the lattice

A Lieb–Robinson estimate with any fixed finite speed allows the spatial
cutoff to be removed uniformly on a bounded interval of signed time.
Its speed can exceed both speeds used to calibrate the limiting cone.
We use a polynomial prefactor to allow division by a vanishing equilibrium
normalization.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ContDiff

namespace Quench

def latticeLoss (ν : Measure Lab) (n : ℝ) (y : ℝ × ℝ) :=
  latticeSum n (fun X => wave (-y.1) X * siteLoss ν X y.2)

/-- The energy and momentum variables have already been rescaled. Thus a
velocity V in these coordinates gives a microscopic distance V n |T|. -/
structure Propagation (ν : Measure Lab) (n B b c V : ℝ) : Prop where
  scale : 0 < n
  amplitude : 0 ≤ B
  rate : 0 < c
  speed : 0 ≤ V
  bound : ∀ (j : ℤ) (T : ℝ), ‖labResponse ν ((j:ℝ)/n) T‖ ≤
    B * n^b * Real.exp (-c * (|(j:ℝ)| - V*n* |T|))

def expSeries (c : ℝ) := ∑' j : ℤ, Real.exp (-(c/2) * |(j:ℝ)|)

variable {ν : Measure Lab} {n B b c V : ℝ} {χ : ℝ → ℝ}

theorem expSeries_summable (hc : 0 < c) :
    Summable (fun j : ℤ => Real.exp (-(c/2) * |(j:ℝ)|)) := by
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-(c/2))).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, mul_comm (-(c/2)), Real.exp_nat_mul]
  exact ⟨hs,hs⟩

theorem Propagation.siteLoss (h : Propagation ν n B b c V) (j : ℤ) (s : ℝ) :
    ‖Quench.siteLoss ν ((j:ℝ)/n) s‖ ≤
      B * n^b * Real.exp (-c * (|(j:ℝ)| - V*n* |s|)) * |s| := by
  have hn := h.scale
  have hB := h.amplitude
  have hc := h.rate
  have hV := h.speed
  have hb (t : ℝ) (ht : t ∈ uIoc 0 s) : ‖labResponse ν ((j:ℝ)/n) t‖ ≤
      B * n^b * Real.exp (-c * (|(j:ℝ)| - V*n* |s|)) := by
    have hs := time_interval_bound (uIoc_subset_uIcc ht)
    refine (h.bound j t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hc.le))) (by positivity))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hs (by positivity)) _
  simpa only [sub_zero, Quench.siteLoss] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem Propagation.summable (h : Propagation ν n B b c V) (y : ℝ × ℝ) :
    Summable (fun j : ℤ => wave (-y.1) (j/n) * Quench.siteLoss ν (j/n) y.2) := by
  have hs := (expSeries_summable (show 0 < 2*c by linarith [h.rate])).mul_left
    (B*n^b * Real.exp (c*(V*n* |y.2|)) * |y.2|)
  refine hs.of_norm_bounded (fun j => ?_)
  rw [norm_mul,norm_wave,one_mul]
  refine (h.siteLoss j y.2).trans_eq ?_
  rw [show -c*(|(j:ℝ)| - V*n* |y.2|) = c*(V*n* |y.2|) + -(2*c/2) * |(j:ℝ)| by ring, Real.exp_add]
  ring

theorem Propagation.exterior (h : Propagation ν n B b c V) (j : ℤ) (s : ℝ)
    (hj : 2*V* |s| + 2 ≤ |(j:ℝ)/n|) :
    ‖Quench.siteLoss ν ((j:ℝ)/n) s‖ ≤
      B * n^b * Real.exp (-c*n) * |s| * Real.exp (-(c/2) * |(j:ℝ)|) := by
  have hn := h.scale
  have hB := h.amplitude
  have hc := h.rate
  rw [abs_div,abs_of_pos hn,le_div_iff₀ hn] at hj
  have he : -c * (|(j:ℝ)| - V*n* |s|) ≤ -c*n + -(c/2) * |(j:ℝ)| := by
    nlinarith [mul_le_mul_of_nonneg_left hj hc.le]
  refine (h.siteLoss j s).trans ?_
  rw [mul_right_comm _ |s| (Real.exp _), mul_assoc (B*n^b) (Real.exp (-c*n)), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)) (abs_nonneg _)

theorem Propagation.window_error (h : Propagation ν n B b c V)
    (hk : HasCompactSupport χ) (hb : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1)
    {U : ℝ} (hχ : ∀ X, |X| ≤ 2*V*U + 2 → χ X = 1)
    (y : ℝ × ℝ) (hy : |y.2| ≤ U) :
    ‖latticeLoss ν n y - latticeEndpoint ν n χ y‖ ≤
      n⁻¹ * (B * n^b * Real.exp (-c*n) * U * expSeries c) := by
  let f := fun j : ℤ => wave (-y.1) (j/n) * Quench.siteLoss ν (j/n) y.2
  let g := fun j : ℤ => wave (-y.1) (j/n) * (χ (j/n) : ℂ) * Quench.siteLoss ν (j/n) y.2
  have hf : Summable f := h.summable y
  obtain ⟨S,hS⟩ := finite_grid h.scale hk.isCompact
  have hg : Summable g := summable_of_ne_finset_zero (s := S) (fun j hj => by
    simp [g,image_eq_zero_of_notMem_tsupport (hS j hj)])
  have hn := h.scale
  have hB := h.amplitude
  have hU := (abs_nonneg _).trans hy
  have he (j : ℤ) : ‖f j - g j‖ ≤
      B * n^b * Real.exp (-c*n) * U * Real.exp (-(c/2) * |(j:ℝ)|) := by
    by_cases hj : |(j:ℝ)/n| ≤ 2*V*U + 2
    · simp only [f,g,hχ _ hj,ofReal_one,mul_one,sub_self,norm_zero]
      positivity
    have hs := h.exterior j y.2 (le_trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hy (by have := h.speed; positivity)) 2)
      (le_of_not_ge hj))
    have hχ' : ‖1 - (χ (j/n) : ℂ)‖ ≤ 1 := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hb _).2)]
      exact sub_le_self _ (hb _).1
    rw [show f j - g j = (1 - (χ (j/n) : ℂ)) * f j by unfold f g; ring, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ').trans ?_
    simp only [f,norm_mul,norm_wave,one_mul]
    exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by positivity)) (Real.exp_pos _).le)
  have hs := (expSeries_summable h.rate).mul_left (B*n^b * Real.exp (-c*n) * U)
  change ‖(n:ℂ)⁻¹ * ∑' j, f j - (n:ℂ)⁻¹ * ∑' j, g j‖ ≤ _
  rw [← mul_sub, ← hf.tsum_sub hg, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hn.le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn.le)
  have hd := (hf.sub hg).norm
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum he hs).trans_eq ?_)
  rw [tsum_mul_left, expSeries]

end Quench
end
