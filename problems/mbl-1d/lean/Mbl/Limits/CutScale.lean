module

public import Mbl.Limits.LocalSpectrumLoss

/-!
# Choosing a charge-transfer cut for every time

The distance to a usable cut can grow with the length of its insulating
interval. A logarithmic choice of length balances that distance against
the remaining current. One constant works for every realization of the
distance bound, every observation time and every volume.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter
open scoped Topology

namespace CutScale

open Slow

variable {g μ C α : ℝ}

private lemma length_estimate (hg : 0 < g) (hμ : 0 < μ) (l₀ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ l : ℕ, l₀ ≤ l ∧
        (l : ℝ)^2 * Real.exp (μ*l) ≤ D * height T^2 * T^(μ/(g+μ)) ∧
        T * Real.exp (-g*l) ≤ T^(μ/(g+μ)) := by
  let a := g+μ
  have ha : 0 < a := add_pos hg hμ
  let L := (l₀ : ℝ) + 1 + a⁻¹
  refine ⟨L^2 * Real.exp (μ * (l₀+1)),by unfold L; positivity,fun T hT => ?_⟩
  have hp := zero_lt_one.trans_le hT
  let l := l₀ + ⌈Real.log T / a⌉₊
  have hl : Real.log T / a ≤ (l : ℝ) := by
    unfold l
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  have hu : (l : ℝ) ≤ l₀ + 1 + Real.log T / a := by
    unfold l
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hT) ha.le)]
  have hs : (l : ℝ) ≤ L * height T := by
    refine hu.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (height_one hT)
      (by positivity : 0 ≤ (l₀ : ℝ) + 1)
    have h₂ := mul_le_mul_of_nonneg_left
      (show Real.log T ≤ height T by unfold height; linarith) (inv_pos.mpr ha).le
    unfold L
    rw [div_eq_inv_mul]
    linarith
  refine ⟨l,Nat.le_add_right _ _,?_,?_⟩
  · have he : Real.exp (μ*l) ≤ Real.exp (μ * (l₀+1)) * T^(μ/a) := by
      rw [Real.rpow_def_of_pos hp, ← Real.exp_add, Real.exp_le_exp]
      convert mul_le_mul_of_nonneg_left hu hμ.le using 1
      ring
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2) he
      (Real.exp_pos _).le (sq_nonneg _)).trans_eq ?_
    unfold a
    ring
  · have he : Real.log T + -g*l ≤ Real.log T * (μ/(g+μ)) := by
      have hi := mul_le_mul_of_nonneg_left hl hg.le
      refine (show Real.log T + -g*l ≤ Real.log T - g*(Real.log T/a) by linarith).trans_eq ?_
      change Real.log T - g*(Real.log T/a) = Real.log T * (μ/a)
      field_simp
      unfold a
      ring
    have hh := Real.exp_le_exp.mpr he
    rw [Real.exp_add, Real.exp_log hp, ← Real.rpow_def_of_pos hp] at hh
    exact hh

/-- At the balancing exponent one can keep the explicit squared
logarithm in the bound. -/
theorem select_log (hg : 0 < g) (hμ : 0 < μ) (hC : 0 ≤ C) (l₀ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Y : ℝ} {d : ℕ → ℝ}, 0 ≤ Y →
      (∀ l : ℕ, l₀ ≤ l → d l ≤ Y * (l : ℝ)^2 * Real.exp (μ*l)) →
      ∀ t : ℝ, ∃ l : ℕ, l₀ ≤ l ∧
        2 * d l + C * |t| * Real.exp (-g*l) ≤
          K * (1+Y) * height (1+|t|)^2 * (1+|t|)^(μ/(g+μ)) := by
  obtain ⟨D,hD,hd⟩ := length_estimate hg hμ l₀
  refine ⟨2*D + C,by positivity,?_⟩
  intro Y d hY h t
  let T := 1+|t|
  have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg t)
  obtain ⟨l,hl,hs,he⟩ := hd T hT
  refine ⟨l,hl,?_⟩
  have hd₁ : d l ≤ Y * (D * height T^2 * T^(μ/(g+μ))) := by
    have ha := h l hl
    rw [mul_assoc] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left hs hY)
  have hd₂ : C * |t| * Real.exp (-g*l) ≤ C * (height T^2 * T^(μ/(g+μ))) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    have hp := zero_lt_one.trans_le hT
    exact ((mul_le_mul_of_nonneg_right (show |t| ≤ T by unfold T; linarith)
      (Real.exp_pos _).le).trans he).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (height_one hT)))
  have hk : 2*Y*D+C ≤ (2*D+C)*(1+Y) := by nlinarith
  have hp := zero_lt_one.trans_le hT
  have hw := mul_le_mul_of_nonneg_right hk (show 0 ≤ height T^2 * T^(μ/(g+μ)) by positivity)
  change _ ≤ (2*D+C)*(1+Y)*height T^2*T^(μ/(g+μ))
  linarith

/-- For every strictly larger exponent the logarithmic correction
can be absorbed into a constant independent of the disorder. -/
theorem select (hg : 0 < g) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hα : μ/(g+μ) < α) (l₀ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Y : ℝ} {d : ℕ → ℝ}, 0 ≤ Y →
      (∀ l : ℕ, l₀ ≤ l → d l ≤ Y * (l : ℝ)^2 * Real.exp (μ*l)) →
      ∀ t : ℝ, ∃ l : ℕ, l₀ ≤ l ∧
        2 * d l + C * |t| * Real.exp (-g*l) ≤ K * (1+Y) * (1+|t|)^α := by
  obtain ⟨K,hK,hk⟩ := select_log hg hμ hC l₀
  obtain ⟨L,hL,hl⟩ := absorb_height (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hα)
  refine ⟨K*L,mul_pos hK hL,?_⟩
  intro Y d hY hd t
  obtain ⟨l,hn,he⟩ := hk hY hd t
  have hw := hl (1+|t|) (le_add_of_nonneg_right (abs_nonneg t))
  rw [Real.rpow_two] at hw
  refine ⟨l,hn,he.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ K * (1+Y) * (1+|t|)^(μ/(g+μ)))
  rw [Real.rpow_sub (by positivity : 0 < 1+|t|)] at hh
  convert hh using 1
  · ring
  · field_simp

end CutScale

end Mbl.Limits
