module

public import Mbl.Limits.LocalSpectrumScale

/-!
# Separating the overlap from the observation time

Rescaling time by a factor u costs u raised to η, with a logarithmic
correction absorbed into any positive additional power of u. In
particular the estimate is uniform over all positive overlaps.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter
open scoped Topology

namespace Slow

variable {T u η ε : ℝ}

/-- A positive real power of the logarithmic height is majorized by
any strictly positive power of the time, uniformly for all times ≥ 1. -/
lemma absorb_height {p : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 ≤ u → height u^p ≤ C * u^ε := by
  let d := ε / p
  have hd : 0 < d := div_pos hε hp
  refine ⟨(1 + d⁻¹)^p, by positivity, fun u hu => ?_⟩
  have hu0 := zero_lt_one.trans_le hu
  have hl : height u ≤ (1+d⁻¹) * u^d := by
    have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 d)
    rw [Real.log_rpow hu0] at he
    have hh : Real.log u ≤ d⁻¹ * u^d := by
      rw [inv_mul_eq_div, le_div_iff₀ hd]
      linarith
    unfold height
    linarith [Real.one_le_rpow hu hd.le]
  refine (Real.rpow_le_rpow (height_pos hu).le hl hp.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu0.le,
    show d*p = ε from div_mul_cancel₀ _ hp.ne']

lemma height_mul (hu : 1 ≤ u) (hT : 1 ≤ T) :
    height (u*T) ≤ height u * height T := by
  unfold height
  rw [Real.log_mul (by positivity) (by positivity)]
  nlinarith [Real.log_nonneg hu,Real.log_nonneg hT]

/-- A scale change can cost any power strictly above η, with one
constant for every observation time and every scale factor. -/
theorem rescale (hη : 0 ≤ η) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ u T : ℝ, 1 ≤ u → 1 ≤ T →
      loss η (u*T) ≤ K * u^(η+ε) * loss η T := by
  have hd := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨C,hC,hh⟩ := absorb_height (show 0 < 1 + 2 * η + 1 by linarith) hε
  refine ⟨C * (1 + 1 / Real.log 2),by positivity,fun u T hu hT => ?_⟩
  have hut : 1 ≤ u*T := one_le_mul_of_one_le_of_one_le hu hT
  have h₁ := height_pos hu
  have h₂ := height_pos hT
  have h₃ := height_pos hut
  have he : 1 + Real.log (height u) / Real.log 2 ≤ (1 + 1 / Real.log 2) * height u := by
    have hq : Real.log (height u) ≤ height u := by
      linarith [Real.log_le_sub_one_of_pos h₁]
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add (height_one hu) (div_le_div_of_nonneg_right hq hd.le)
  have hl : Real.log (2 * height (u*T)) ≤
      ((1 + 1 / Real.log 2) * height u) * Real.log (2 * height T) := by
    refine (Real.log_le_log (by positivity : 0 < 2 * height (u*T))
      (mul_le_mul_of_nonneg_left (height_mul hu hT) (by norm_num))).trans ?_
    exact (log_product (height_one hu) (height_one hT)).trans
      (mul_le_mul_of_nonneg_right he (log_height_pos hT).le)
  have hw := Real.rpow_le_rpow h₃.le (height_mul hu hT) (show 0 ≤ 1 + 2 * η by linarith)
  unfold loss
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ (u*T)^η)) hl (log_height_pos hut).le (by positivity)).trans ?_
  rw [Real.mul_rpow h₁.le h₂.le, Real.mul_rpow (by positivity : 0 ≤ u)
    (by positivity : 0 ≤ T), Real.rpow_add (by positivity : 0 < u)]
  have hk := hh u hu
  rw [Real.rpow_add h₁, Real.rpow_one] at hk
  have ht := log_height_pos hT
  have hz := mul_le_mul_of_nonneg_right hk (by positivity :
    0 ≤ (1 + 1 / Real.log 2) * u^η * T^η * height T^(1+2*η) * Real.log (2 * height T))
  convert hz using 1 <;> ring

/-- The reciprocal profile exceeds a constant times T raised to −α
for any α strictly above η. -/
theorem power (hη : 0 ≤ η) {α : ℝ} (hα : η < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → loss η T ≤ K * T^α := by
  obtain ⟨C,hC,h⟩ := rescale hη (sub_pos.mpr hα)
  refine ⟨C * loss η 1, mul_pos hC (loss_pos η le_rfl), fun T hT => ?_⟩
  have he := h T 1 hT le_rfl
  rw [mul_one, add_sub_cancel] at he
  exact he.trans_eq (by ring)

/-- At a subintegrable exponent η the integrated lower bound diverges
along all sufficiently long windows. -/
theorem diverges (hη : 0 ≤ η) (he : η < 1) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun T : ℝ => T * (B / loss η T)) atTop atTop := by
  obtain ⟨α,hα,h1⟩ := exists_between he
  obtain ⟨K,hK,h⟩ := power hη hα
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h1)).const_mul_atTop (div_pos hB hK)
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hp := zero_lt_one.trans_le hT
  rw [Real.rpow_sub hp, Real.rpow_one]
  have hd := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hB.le (loss_pos η hT) (h T hT)) hp.le
  exact le_trans (le_of_eq (by ring)) hd

end Slow

end Mbl.Limits
