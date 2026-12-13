module

public import Squeezing.ExchangeStarTransition

@[expose] public section

/-!
# Dependence of the two-level response on the star charge

The term linear in the charge ratio has a double zero in the offset.
The quadratic term has one zero and its coefficient is fixed by B₁.
The remaining error has a double zero in both variables.
-/

noncomputable section
namespace Squeezing.ExchangeStar.Rabi
open Radial

def a₁ (u z : ℝ) := -Ω*z^2*F₁ u (radius (z^2))

variable {C K r u : ℝ}

theorem mix_range (hr : |r| ≤ 1/2) : 0 ≤ mix r ∧ mix r ≤ 1 := by
  have hn : 0 ≤ mix r := Real.sqrt_nonneg _
  exact ⟨hn,by nlinarith [mix_sq (show |r| ≤ 1 by linarith)]⟩

theorem mix_loss (hr : |r| ≤ 1/2) : |mix r - 1| ≤ r^2 := by
  obtain ⟨hn,hl⟩ := mix_range hr
  rw [abs_of_nonpos (by linarith)]
  nlinarith [mix_sq (show |r| ≤ 1 by linarith)]

theorem shifted_abs (r z : ℝ) : |z^2-Ω*r*z-z^2| = Ω*|r*z| := by
  rw [show z^2-Ω*r*z-z^2 = -(Ω*(r*z)) by ring,abs_neg,abs_mul,abs_of_pos omega_pos]

theorem a₁_bound (b : Bounded C K) (hu : |u| ≤ C) (z : ℝ) : |a₁ u z| ≤ Ω*K*z^2 := by
  have ho := omega_pos
  rw [a₁,abs_mul,abs_mul,abs_neg,abs_of_pos ho,abs_of_nonneg (sq_nonneg z)]
  apply (mul_le_mul_of_nonneg_left (b.F₁_le hu (lower_nonpos.trans (sq_nonneg z)))
    (by positivity)).trans
  exact le_of_eq (by ring)

theorem charge_identity (r u z : ℝ) :
    response r u z - (A u z + r*a₁ u z - r^2*B₁ u*z) =
      z*(F₀ u (L r z)-F₀ u (radius (z^2))-F₁ u (radius (z^2))*(z^2-Ω*r*z-z^2))
      - r^2*z*(F₀ u (L r z) - F₀ u (radius 0)) := by
  rw [response,factored,a₁,at_zero₀]
  ring

theorem charge_bound (b : Bounded C K) (hu : |u| ≤ C) (hr : |r| ≤ 1/2)
    {z : ℝ} (hz : |z| ≤ 1) :
    |response r u z - (A u z + r*a₁ u z - r^2*B₁ u*z)| ≤ K*(Ω^2+1+Ω)*r^2*z^2 := by
  have ho := omega_pos
  have hk := b.pos
  have ht := b.F_taylor hu (lower_le hr z) (lower_nonpos.trans (sq_nonneg z))
  have hd := b.F_delta hu (lower_le hr z) lower_nonpos
  rw [radius_shift] at ht
  rw [radius_shift,sub_zero] at hd
  have hs : |z^2-Ω*r*z| ≤ (1+Ω)*|z| := by
    rw [show z^2-Ω*r*z = (z-Ω*r)*z by ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos ho]
    exact add_le_add hz (mul_le_of_le_one_right ho.le (by linarith))
  rw [charge_identity]
  apply (abs_sub _ _).trans
  rw [abs_mul z,abs_mul (r^2*z),abs_mul (r^2),abs_of_nonneg (sq_nonneg r)]
  apply (add_le_add (mul_le_mul hz ht (abs_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hs hk.le)) (by positivity))).trans
  rw [show z^2-Ω*r*z-z^2 = -Ω*r*z by ring]
  simp only [mul_pow,neg_sq]
  rw [←sq_abs z]
  exact le_of_eq (by ring)

theorem charge_uniform (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r u z : ℝ, |r| ≤ 1/2 → |u| ≤ C → |z| ≤ 1 →
      |a₁ u z| ≤ K*z^2 ∧
      |response r u z - (A u z + r*a₁ u z - r^2*B₁ u*z)| ≤ K*r^2*z^2 := by
  obtain ⟨K,b⟩ := bounded C
  have ho := omega_pos
  have hk := b.pos
  refine ⟨K*(Ω^2+1+Ω),by positivity,fun r u z hr hu hz =>
    ⟨(a₁_bound b hu z).trans ?_,charge_bound b hu hr hz⟩⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
  nlinarith [mul_nonneg hk.le (sq_nonneg Ω)]

end Squeezing.ExchangeStar.Rabi
