module

public import Squeezing.ExchangeStarSine

@[expose] public section

/-!
# Uniform sine expansion of the resonant exchange response

The phase error passes through the sine with no loss. To bound the
remaining terms near zero, factor the seventh power before using
compactness in time and offset. For larger offsets the seventh power
already dominates all five lower powers.
-/

noncomputable section
namespace Squeezing.ExchangeStar

namespace Expansion

def Q (C D E y : ℝ) := C + y^2*(D + E*y^2)

def R (C D E y : ℝ) :=
  let b := D + E*y^2
  let q := Q C D E y
  0-(3*C^2*E + 3*C*b^2 + y^2*b^3)/6 + b*(q^4+q^3*C+q^2*C^2+q*C^3+C^4)/120

def poly (C D E y : ℝ) := C*y + (D-C^3/6)*y^3 + (E-C^2*D/2+C^5/120)*y^5

set_option maxHeartbeats 600000 in
theorem factor (C D E y : ℝ) :
    y*Q C D E y - (y*Q C D E y)^3/6 + (y*Q C D E y)^5/120 - poly C D E y =
      R C D E y * y^7 := by
  unfold poly R Q
  ring

theorem local_bound (C D E y : ℝ) :
    |Real.sin (y*Q C D E y) - poly C D E y| ≤
      (|Q C D E y|^7 + |R C D E y|) * |y|^7 := by
  apply (abs_sub_le _ (y*Q C D E y - (y*Q C D E y)^3/6 + (y*Q C D E y)^5/120) _).trans
  rw [factor,add_mul,abs_mul,abs_pow]
  apply add_le_add_left
  have ht := sine_seven (y*Q C D E y)
  exact ht.trans_eq (by rw [abs_mul,mul_pow,mul_comm])

theorem outer_bound (C D E y : ℝ) (hy : 1 ≤ |y|) :
    |Real.sin (y*Q C D E y) - poly C D E y| ≤
      (1 + (|C| + |D-C^3/6| + |E-C^2*D/2+C^5/120|)) * |y|^7 := by
  unfold poly
  conv_rhs => rw [add_mul,one_mul,add_mul,add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add ((Real.abs_sin_le_one _).trans (one_le_pow₀ hy))
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by decide)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (abs_nonneg _))
  · rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (abs_nonneg _)

def scale (C D E y : ℝ) :=
  max (|Q C D E y|^7 + |R C D E y|) (1 + (|C| + |D-C^3/6| + |E-C^2*D/2+C^5/120|))

theorem polynomial_uniform (a ρ g C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u y : ℝ, |u| ≤ C →
      |Real.sin (y*Q (c a ρ g u) (d a ρ g u) (e a ρ g u) y) -
        poly (c a ρ g u) (d a ρ g u) (e a ρ g u) y| ≤ K*|y|^7 := by
  let f : ℝ × ℝ → ℝ := fun p =>
    scale (c a ρ g p.1) (d a ρ g p.1) (e a ρ g p.1) p.2
  have hf : Continuous f := by unfold f scale R Q; fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -C) (b := C) |>.prod
    (isCompact_Icc (a := (-1:ℝ)) (b := 1))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|K|+1,by positivity,fun u y hu => ?_⟩
  have hb : ∀ x : ℝ, |x| ≤ 1 →
      scale (c a ρ g u) (d a ρ g u) (e a ρ g u) x ≤ |K|+1 := by
    intro x hx
    exact (le_abs_self (f (u,x))).trans (by
      rw [← Real.norm_eq_abs]
      exact (hK (u,x) ⟨abs_le.mp hu,abs_le.mp hx⟩).trans
        ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)))
  rcases le_total |y| 1 with h|h
  · exact (local_bound _ _ _ _).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (hb y h)) (by positivity))
  · exact (outer_bound _ _ _ _ h).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hb 0 (by simp))) (by positivity))

theorem phase_uniform (a ρ g C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u y : ℝ, |u| ≤ C →
      |a*u*y - ρ*g*A u (g*y) -
        y*Q (c a ρ g u) (d a ρ g u) (e a ρ g u) y| ≤ K*|y|^7 := by
  obtain ⟨K,hK,hA⟩ := response_uniform C
  refine ⟨|ρ*g| * K * |g|^7,by positivity,fun u y hu => ?_⟩
  have he : a*u*y - ρ*g*A u (g*y) - y*Q (c a ρ g u) (d a ρ g u) (e a ρ g u) y =
      -(ρ*g) * (A u (g*y) - (B₁ u*(g*y) + B₃ u*(g*y)^3 + B₅ u*(g*y)^5)) := by
    unfold Q c d e
    ring
  rw [he,abs_mul,abs_neg]
  apply (mul_le_mul_of_nonneg_left (hA u (g*y) hu) (abs_nonneg _)).trans
  rw [abs_mul g y,mul_pow]
  exact le_of_eq (by ring)

end Expansion

open Expansion in
/-- A single seventh-order remainder bound for all offsets and times on a fixed compact interval. -/
theorem uniform (a ρ g C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u y : ℝ, |u| ≤ C →
      |signal a ρ g u y - (c a ρ g u*y + cubic a ρ g u*y^3 + quintic a ρ g u*y^5)| ≤
        K*|y|^7 := by
  obtain ⟨K₁,h₁,hA⟩ := phase_uniform a ρ g C
  obtain ⟨K₂,h₂,hB⟩ := polynomial_uniform a ρ g C
  refine ⟨K₁+K₂,by positivity,fun u y hu => ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((Real.abs_sin_sub_sin_le _ _).trans (hA u y hu)) (hB u y hu))

end Squeezing.ExchangeStar
