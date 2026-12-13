module

public import Squeezing.ExchangeStarCharge

@[expose] public section

/-!
# Effect of a charge imbalance on the transition

The loss of the mixing amplitude is quadratic in r. The remaining
change depends on the shifted radial coordinate z² − Ωrz and on the
gap Ω − 2rz, so it is bounded by a constant times |rz|.
-/

noncomputable section
namespace Squeezing.ExchangeStar.Rabi
open Radial

def correction (r u z : ℝ) :=
  coords (G₀ u (L r z)-G₀ u (radius (z^2)))
    (Ω/2*(F₀ u (L r z)-F₀ u (radius (z^2))) - r*z*F₀ u (L r z))

theorem correction_identity (r u z : ℝ) :
    transition r u z - transition 0 u z =
      ((mix r-1:ℝ):ℂ)*transition 0 u z + (mix r:ℂ)*correction r u z := by
  rw [transition_zero,transition,correction]
  unfold coords gap
  push_cast
  ring

variable {C K r u : ℝ}

theorem correction_bound (b : Bounded C K) (hu : |u| ≤ C) (hr : |r| ≤ 1/2) (z : ℝ) :
    ‖correction r u z‖ ≤ (K*Ω + Ω/2*K*Ω + K)*|r*z| := by
  have ho := omega_pos
  have hf := b.F_delta hu (lower_le hr z) (lower_nonpos.trans (sq_nonneg z))
  have hg := b.G_delta hu (lower_le hr z) (lower_nonpos.trans (sq_nonneg z))
  have hb := b.F₀_le hu (lower_le hr z)
  rw [radius_shift,shifted_abs] at hf hg
  rw [radius_shift] at hb
  unfold correction
  apply (norm_coords _ _).trans
  apply (add_le_add hg (abs_sub _ _)).trans
  rw [abs_mul (Ω/2),abs_of_pos (show 0 < Ω/2 by positivity),abs_mul (r*z)]
  apply (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg (r*z))))).trans
  exact le_of_eq (by ring)

theorem central_bound (b : Bounded C K) (hu : |u| ≤ C) (z : ℝ) :
    ‖transition 0 u z‖ ≤ K+Ω*K/2+|C| := by
  have ho := omega_pos
  have hx := lower_nonpos.trans (sq_nonneg z)
  rw [transition_zero]
  apply (norm_coords _ _).trans
  apply (add_le_add (b.G₀_le hu hx) (abs_sub _ _)).trans
  rw [abs_div,abs_mul,abs_of_pos ho,abs_of_pos (show (0:ℝ) < 2 by norm_num),add_assoc]
  exact add_le_add le_rfl (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (b.F₀_le hu hx) ho.le) (by norm_num))
    (hu.trans (le_abs_self C)))

theorem shift_bound (b : Bounded C K) (hu : |u| ≤ C) (hr : |r| ≤ 1/2) (z : ℝ) :
    ‖transition r u z - transition 0 u z‖ ≤
      r^2*(K+Ω*K/2+|C|) + (K*Ω + Ω/2*K*Ω + K)*|r*z| := by
  have ho := omega_pos
  have hk := b.pos
  rw [correction_identity]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply add_le_add (mul_le_mul (mix_loss hr) (central_bound b hu z) (norm_nonneg _) (sq_nonneg r))
  rw [abs_of_nonneg (mix_range hr).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mix_range hr).2).trans (correction_bound b hu hr z)

/-- The transition estimate holds for every offset, including offsets outside the central window. -/
theorem transition_uniform (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r u z : ℝ, |r| ≤ 1/2 → |u| ≤ C →
      ‖connection r u z 1 - connection 0 u z 1‖ ≤ K*(r^2 + |r*z|) := by
  obtain ⟨K,b⟩ := bounded C
  have ho := omega_pos
  have hk := b.pos
  refine ⟨max (K+Ω*K/2+|C|) (K*Ω+Ω/2*K*Ω+K),by positivity,fun r u z hr hu => ?_⟩
  rw [off_diagonal (show |r| < 1 by linarith),off_diagonal (by norm_num : |(0:ℝ)| < 1),mul_add]
  apply (shift_bound b hu hr z).trans
  rw [mul_comm (r^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end Squeezing.ExchangeStar.Rabi
