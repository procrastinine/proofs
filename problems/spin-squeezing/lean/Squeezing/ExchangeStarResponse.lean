module

public import Squeezing.ExchangeStarDerivative

@[expose] public section

/-!
# A uniform remainder for the exchange response

The third derivative in h = z² is bounded even on the unbounded
half-line h ≥ 0. Applying the mean value bound three times gives a
global seventh-order error in the physical offset z.
-/

noncomputable section
namespace Squeezing.ExchangeStar
open Set

/-- Integrate a derivative bound along the segment from zero to z. -/
theorem step (f g : ℝ → ℝ) (k : ℕ) {K z : ℝ} (hK : 0 ≤ K) (hf : f 0 = 0)
    (hd : ∀ x ∈ uIcc 0 z, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ uIcc 0 z, |g x| ≤ K*|x|^k) : |f z| ≤ K*|z|^(k+1) := by
  have hbound : ∀ x ∈ uIcc 0 z, ‖g x‖ ≤ K*|z|^k := by
    intro x hx
    have hle : |x| ≤ |z| := by
      exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg z)) (neg_abs_le z)).trans hx.1,
        hx.2.trans (max_le (abs_nonneg z) (le_abs_self z))⟩
    rw [Real.norm_eq_abs]
    exact (hg x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hle k) hK)
  have hb := (convex_Icc (min 0 z) (max 0 z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun x hx => (hd x hx).hasDerivWithinAt) hbound
    (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 z) right_mem_uIcc
  simpa only [hf,sub_zero,Real.norm_eq_abs,pow_succ,mul_assoc] using hb

namespace Radial

def bound (C : ℝ) := 2*Ω*(384*|C| + 456*|C| * 1 + 96*|C|^2*1 + 8*|C|^3*1 + 840*1) + 1

theorem bound_pos (C : ℝ) : 0 < bound C := by
  have := omega_pos
  unfold bound
  positivity

theorem bounded {C u l : ℝ} (hu : |u| ≤ C) (hl : Ω ≤ l) : |F₃ u l| ≤ bound C := by
  have ho := omega_pos
  have hp : 1 ≤ l := by unfold Ω at hl; linarith [Real.two_le_pi]
  have hl' : 0 < l := by linarith
  have hC := hu.trans (le_abs_self C)
  rw [F₃,abs_mul,abs_of_pos (show 0 < 2*Ω by positivity)]
  unfold bound
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_sub _ _).trans
      apply add_le_add
      · apply (abs_sub _ _).trans
        apply add_le_add
        · norm_num [abs_div,abs_mul,abs_pow,abs_of_pos hl']
          exact (div_le_self (by positivity) (one_le_pow₀ hp)).trans (by gcongr)
        · norm_num [abs_div,abs_mul,abs_pow,abs_of_pos hl']
          apply (div_le_self (by positivity) (one_le_pow₀ hp)).trans
          exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (by gcongr)
      · norm_num [abs_div,abs_mul,abs_pow,abs_of_pos hl']
        apply (div_le_self (by positivity) (one_le_pow₀ hp)).trans
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (by
          nlinarith [sq_abs u,sq_abs C,pow_le_pow_left₀ (abs_nonneg u) hC 2])
    · norm_num [abs_div,abs_mul,abs_pow,abs_of_pos hl']
      apply (div_le_self (by positivity) (one_le_pow₀ hp)).trans
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (by gcongr)
  · norm_num [abs_div,abs_mul,abs_pow,abs_of_pos hl']
    apply (div_le_self (by positivity) (one_le_pow₀ hp)).trans
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

def R₂ (u x : ℝ) := F₂ u (radius x) - F₂ u (radius 0)
def R₁ (u x : ℝ) := F₁ u (radius x) - (F₁ u (radius 0) + F₂ u (radius 0)*x)
def R₀ (u x : ℝ) := F₀ u (radius x) -
  (F₀ u (radius 0) + F₁ u (radius 0)*x + F₂ u (radius 0)/2*x^2)

private theorem pos_step (f g : ℝ → ℝ) (k : ℕ) {K z : ℝ} (hK : 0 ≤ K) (hz : 0 ≤ z)
    (hf : f 0 = 0) (hd : ∀ x, 0 ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → |g x| ≤ K*x^k) : |f z| ≤ K*z^(k+1) := by
  have ht : ∀ x ∈ uIcc 0 z, 0 ≤ x := fun x hx => (uIcc_of_le hz ▸ hx : x ∈ Icc 0 z).1
  have hb := step f g k (z := z) hK hf (fun x hx => hd x (ht x hx)) (fun x hx => by
    rw [abs_of_nonneg (ht x hx)]
    exact hg x (ht x hx))
  rwa [abs_of_nonneg hz] at hb

theorem remainder₂ {C u z : ℝ} (hu : |u| ≤ C) (hz : 0 ≤ z) :
    |R₂ u z| ≤ bound C*z^1 := by
  apply pos_step (R₂ u) (fun x => F₃ u (radius x)) 0 (bound_pos C).le hz (by simp [R₂])
  · exact fun _ hx => (deriv₂ u hx).sub_const _
  · intro x hx
    simpa only [pow_zero,mul_one] using bounded hu (radius_ge hx)

theorem remainder₁ {C u z : ℝ} (hu : |u| ≤ C) (hz : 0 ≤ z) :
    |R₁ u z| ≤ bound C*z^2 := by
  apply pos_step (R₁ u) (R₂ u) 1 (bound_pos C).le hz (by simp [R₁]) _ (fun x => remainder₂ hu)
  intro x hx
  have ht := (deriv₁ u hx).sub
    (((hasDerivAt_id' x).const_mul (F₂ u (radius 0))).const_add (F₁ u (radius 0)))
  simpa only [R₁,R₂,mul_one] using! ht

theorem remainder₀ {C u z : ℝ} (hu : |u| ≤ C) (hz : 0 ≤ z) :
    |R₀ u z| ≤ bound C*z^3 := by
  apply pos_step (R₀ u) (R₁ u) 2 (bound_pos C).le hz (by simp [R₀]) _ (fun x => remainder₁ hu)
  intro x hx
  have ht := (deriv₀ u hx).sub
    ((((hasDerivAt_id' x).const_mul (F₁ u (radius 0))).const_add (F₀ u (radius 0))).add
      (((hasDerivAt_id' x).pow 2).const_mul (F₂ u (radius 0)/2)))
  convert ht using 1
  · rfl
  norm_num [R₁]
  ring

end Radial

open Radial in
theorem response_uniform (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u z : ℝ, |u| ≤ C →
      |A u z - (B₁ u*z + B₃ u*z^3 + B₅ u*z^5)| ≤ K*|z|^7 := by
  refine ⟨bound C,bound_pos C,fun u z hu => ?_⟩
  have he : A u z - (B₁ u*z + B₃ u*z^3 + B₅ u*z^5) = z*R₀ u (z^2) := by
    rw [factored,R₀,at_zero₀,at_zero₁,at_zero₂]
    ring
  rw [he,abs_mul]
  apply (mul_le_mul_of_nonneg_left (remainder₀ hu (sq_nonneg z)) (abs_nonneg z)).trans
  rw [←sq_abs z]
  exact le_of_eq (by ring)

end Squeezing.ExchangeStar
