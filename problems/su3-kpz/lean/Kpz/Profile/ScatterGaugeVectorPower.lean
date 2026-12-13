import Kpz.Profile.ScatterGaugeRemainder

/-!
# Choice of the comparison scale

A single power of the reciprocal cutoff suffices for the raw spectral
test, separation of the two marked lists and a fixed external threshold.
-/
noncomputable section
open Real Set Filter Topology
namespace Kpz.Profile.Gauge

variable {u v N A H L x t δ : ℝ}

structure ComparisonPower (A δ : ℝ) : Prop where
  growth : 5 ≤ A
  positive : 0 < δ
  error : 217 ≤ A*(δ/2)

theorem power_above {P : ℝ → Prop} (hd : 0 < δ) (hp : ∀ᶠ N in atTop, P N) :
    ∃ A, ComparisonPower A δ ∧ ∀ u : ℝ, 4 < u → ∀ N : ℝ, u^A ≤ N → P N := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp hp
  obtain ⟨A,hA,hA',hA''⟩ := ((eventually_ge_atTop (5:ℝ)).and
    ((eventually_ge_atTop (217/(δ/2))).and
    ((tendsto_rpow_atTop_of_base_gt_one 4 (by norm_num)).eventually_ge_atTop N₀))).exists
  refine ⟨A,⟨hA,hd,(div_le_iff₀ (by positivity : 0 < δ/2)).mp hA'⟩,?_⟩
  intro u hu N hn
  exact h₀ _ (hA''.trans ((Real.rpow_le_rpow (by norm_num) hu.le (by linarith : 0 ≤ A)).trans hn))

namespace ComparisonPower

variable (h : ComparisonPower A δ) (hu : 4 < u) (hn : u^A ≤ N)
include h hu hn

lemma large : 8*u ≤ N := by
  have h₁ := h.growth
  have h₂ : 1 ≤ u := by linarith
  calc
    _ ≤ u^3 := by
      have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hu.le 2
      nlinarith only [mul_le_mul_of_nonneg_right (show 8 ≤ u^2 by linarith)
        (show 0 ≤ u by linarith)]
    _ ≤ u^A := by
      rw [←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le h₂
      norm_num
      linarith
    _ ≤ _ := hn

lemma wide (hv : 0 < v) (hv' : v ≤ 2*u) : 4 ≤ v⁻¹*N := by
  rw [inv_mul_eq_div,le_div_iff₀ hv]
  linarith [h.large hu hn]

lemma separated (hv' : v ≤ 2*u) : 2 / v⁻¹ ≤ N^δ := by
  have h₁ := h.error
  have hd := h.positive
  have hu' : 1 ≤ u := by linarith
  rw [div_inv_eq_mul]
  calc
    _ ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ u by linarith)]
    _ ≤ (u^A)^δ := by
      rw [←Real.rpow_mul (by linarith : 0 ≤ u),← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hu'
      norm_num
      linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hn hd.le

lemma admissible : u^(1/2:ℝ) ≤ N^(1/10:ℝ) := by
  have h₁ := h.growth
  have h₂ : 1 ≤ u := by linarith
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hn (by norm_num : (0:ℝ) ≤ 1/10))
  rw [←Real.rpow_mul (by linarith : 0 ≤ u)]
  exact Real.rpow_le_rpow_of_exponent_le h₂ (by linarith)

end ComparisonPower

lemma small_inv (hu : 4 < u) : u⁻¹ < 1/4 := by
  rw [←one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hu

lemma decay_ratio (hu : 0 < u) :
    (2*u)^(-(1/3:ℝ)) ≤ 4/5*u^(-(1/3:ℝ)) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end Kpz.Profile.Gauge
