import Gacs.MarkedCost

/-!
# Controlling one interaction among overlapping ones

A score `P` is compared with its value `m` after clearing the incident
tests. Both `m` and an upper bound `D` for the ratio of excess score
to count must be constant on the blocks of the generator. The actual
charge `cost` is allowed to depend on all the labels.
-/

noncomputable section
open Finset

namespace Gacs.Detection

variable {X E W : Type*} [Fintype X] [Fintype E]

theorem excess {c q D δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hb : δ ≤ D * q) (u v : ℝ) :
    2 * δ * u * v ≤ c * q * δ * u ^ 2 + 1/c * (D * v ^ 2) := by
  by_cases h : D = 0
  · have : δ = 0 := le_antisymm (by simpa [h] using hb) hδ
    simp [this,h]
  have h₁ : 0 < D := lt_of_le_of_ne hD (Ne.symm h)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hδ (sq_nonneg (c*u)))
  field_simp
  apply (mul_le_mul_iff_right₀ h₁).mp
  linarith only [h₂, sq_nonneg (D*v-c*δ*u)]

namespace Generator

variable (g : Generator X)

theorem interaction {P m q D cost : X → ℝ} {c : ℝ}
    (hc : 0 < c) (hm : g.Preserves m) (hd : g.Preserves D)
    (hp : ∀ x, m x ≤ P x) (hn : ∀ x, 0 ≤ D x)
    (hb : ∀ x, P x - m x ≤ D x * q x) (hu : ∀ x, D x ≤ cost x)
    (v : X → ℝ) :
    ∑ x, 2 * P x * v x * g.act v x ≤
      ∑ x, (c * q x * (P x - m x) + g.h^2 / c * cost x) * v x ^ 2 := by
  have h₁ (x : X) :
      2 * P x * v x * g.act v x ≤ 2*(m x * v x * g.act v x) +
        c * q x * (P x - m x) * v x ^ 2 + 1/c * (D x * g.act v x^2) := by
    linarith only [excess hc (sub_nonneg.mpr (hp x)) (hn x) (hb x) (v x) (g.act v x)]
  have h₂ := sum_le_sum (s := univ) fun x _ => h₁ x
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, g.cancel hm, mul_zero, zero_add,
    ← mul_sum] at h₂
  refine h₂.trans ?_
  simp_rw [add_mul]
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  have hw := mul_le_mul_of_nonneg_left (g.weighted_norm hd hn v) (by positivity : 0 ≤ 1/c)
  refine hw.trans ?_
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro x _
  have h₃ := mul_le_mul_of_nonneg_left (hu x)
    (by positivity : 0 ≤ g.h^2/c * v x ^ 2)
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

end Generator

/-- At a common mark each incident interaction loses a fraction of
the excess upon clearing its tests. Use a supporting functional at
the score *after* the simultaneous decrease. -/
theorem clearing (Φ : (W → ℝ) → ℝ) (z y : W → ℝ) (m : E → W → ℝ) (w : E → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hu : ∑ i, w i ≤ 1)
    (hl : ∑ i, w i • (z - m i) ≤ z - y)
    (L : (W → ℝ) →ₗ[ℝ] ℝ) (ho : Monotone L)
    (ht : ∀ u, L (u-y) ≤ Φ u - Φ y) :
    ∑ i, w i * (Φ z - Φ (m i)) ≤ Φ z - Φ y := by
  have h₁ := ho hl
  rw [map_sum] at h₁
  simp only [map_smul, smul_eq_mul] at h₁
  have h₂ := sub_nonneg.mpr (ht z)
  have h₃ := mul_le_of_le_one_left h₂ hu
  have h₄ := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (ht (m i)) (hn i)
  simp only [map_sub, mul_sub, sum_sub_distrib, ← sum_mul] at h₁ h₃ h₄ ⊢
  linarith only [h₁,h₃,h₄]

end Gacs.Detection
