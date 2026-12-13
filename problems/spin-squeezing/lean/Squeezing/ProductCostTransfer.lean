module

public import Squeezing.GraphCostWindow

@[expose] public section

/-!
# Comparing an imperfect mixed-spin quench with an exact twist

The charge is conserved. Orthogonal projection along its spin action
controls the covariance and the residual standard deviation with the
same error. The polarization p may be any fixed positive value.
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology

structure Transfer {n : ℕ} (ρ : Op (n+2)) (p s R : ℝ) : Prop where
  centered : Centered ρ
  contrast : |magnetization ρ - polarization n p (s/particles n)| ≤ |s| *R/particles n
  response : |cross ρ - Mixed.shear n p (s/particles n)| ≤ |s| *R/Real.sqrt (particles n)
  residual : |Real.sqrt (spinDet ρ) - Real.sqrt (determinant n p (s/particles n))| ≤
    |s| *R/Real.sqrt (particles n)

namespace Transfer

variable {n : ℕ} {ρ : Op (n+2)} {p s R : ℝ}

theorem of_vectors {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hc : Centered ρ) (z y y₀ : V) (hz : ‖z‖ = 1)
    (hy : ‖y‖^2 = secondY ρ) (hb : fit z y = cross ρ)
    (hv : ‖y₀‖^2 = 1 + Mixed.excess n p (s/particles n))
    (hs : fit z y₀ = Mixed.shear n p (s/particles n))
    (he : ‖y-y₀‖ ≤ |s| *R/Real.sqrt (particles n))
    (hp : |magnetization ρ - polarization n p (s/particles n)| ≤ |s| *R/particles n) :
    Transfer ρ p s R := by
  obtain ⟨h₁,h₂⟩ := regression (y₀:=y₀) (u:=0) hz (by simp [fit]) (by simp [fit]) y
  rw [hb,hs,add_zero] at h₁
  rw [PairNoise.noise,PairNoise.noise,hy,hv,hb,hs,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,add_zero] at h₂
  exact ⟨hc,hp,h₁.trans he,h₂.trans he⟩

theorem cross_le (h : Transfer ρ p s R) :
    |cross ρ| ≤ |s| *(|p|+R/Real.sqrt (particles n)) := by
  have he : Mixed.shear n p (s/particles n) = Mixed.shear n 1 (s/particles n) * p := by
    unfold Mixed.shear
    ring
  have hh := (abs_sub_abs_le_abs_sub _ _).trans h.response
  rw [he,abs_mul] at hh
  rw [mul_add,←mul_div_assoc]
  linear_combination hh + |p| * shear_bound n s

theorem uncertainty (h : Transfer ρ p s R) (hp : magnetization ρ ≠ 0) :
    1 ≤ cost ρ * (2 + (s*(|p|+R/Real.sqrt (particles n)))^2) := by
  have ht := h.centered.trial_positive hp
  have hc := h.centered.cost_positive hp
  have hl : 1 ≤ trialCost ρ*(1+cross ρ^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hp)
    rw [mul_one,mul_left_comm,Centered.trial_identity hp]
    exact h.centered.det_lower
  have hv := pow_le_pow_left₀ (abs_nonneg _) h.cross_le 2
  rw [sq_abs,mul_pow,sq_abs,←mul_pow] at hv
  have hi := h.centered.trial_le hp
  apply le_of_mul_le_mul_left _ ht
  linear_combination hi + cost ρ * hl + trialCost ρ * cost ρ * hv

end Transfer

/-- A single error sequence controls the normalized noise at all shears. -/
theorem perturbation (n : ℕ) {p : ℝ} (hp : 0 < p) (s R : ℝ) :
    |s| *R/Real.sqrt (particles n)/Real.sqrt (1+Diffusive.cubic n p s) ≤
      (1+1/p)*3*(|R|/Real.sqrt (scale n)) := by
  have hu : Real.sqrt (prediction n s 0) ≤ (1+1/p)*Real.sqrt (1+Diffusive.cubic n p s) := by
    have hb := bending_nonneg n s
    have hd := Diffusive.cubic_nonneg n p s
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [Real.sq_sqrt (prediction_pos _ _ (le_refl 0)).le,mul_pow,Real.sq_sqrt (by positivity),
      prediction,show Diffusive.cubic n p s = p^2*bending n s by
        unfold Diffusive.cubic bending; ring]
    field_simp
    nlinarith only [hp,mul_nonneg hp.le hb,mul_nonneg (sq_nonneg p) hb,
      mul_nonneg (pow_nonneg hp.le 3) hb,mul_nonneg (pow_nonneg hp.le 4) hb]
  have hd := Diffusive.cubic_nonneg n p s
  have hh := GraphCost.perturbation_bound n s R
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (prediction_pos _ _ (le_refl 0)))] at hh
  rw [div_le_iff₀ (by positivity)]
  exact hh.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))

end Squeezing.ProductCost
