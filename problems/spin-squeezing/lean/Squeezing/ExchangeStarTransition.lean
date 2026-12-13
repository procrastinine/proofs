module

public import Squeezing.ExchangeStarRadialTaylor

@[expose] public section

/-!
# Uniform expansion of the central transition

At zero charge ratio the off-diagonal connection is even in z.
A first-order expansion in z² controls it uniformly through order four.
-/

noncomputable section
namespace Squeezing.ExchangeStar
open Complex (I)
open Radial

namespace Rabi

def coords (x y : ℝ) := (x:ℂ) + I*(y:ℂ)

theorem norm_coords (x y : ℝ) : ‖coords x y‖ ≤ |x| + |y| := by
  apply (norm_add_le _ _).trans
  simp

theorem R₀_eq (u : ℝ) :
    R₀ u = coords (G₀ u (radius 0)) (Ω*F₀ u (radius 0)/2-u) := by
  have ho := omega_pos
  rw [at_zero₀,radius_zero,R₀,coords,G₀,B₁,mul_comm u Ω]
  have h₁ : Ω*(1-Real.cos (Ω*u))/Ω^2 = (1-Real.cos (Ω*u))/Ω := by field_simp
  have h₂ : Ω*(2/Ω*(u-Real.sin (Ω*u)/Ω))/2-u = -(Real.sin (Ω*u)/Ω) := by field_simp; ring
  rw [h₁,h₂,Complex.ofReal_neg]
  ring

theorem R₂_eq (u : ℝ) :
    R₂ u = coords (G₁ u (radius 0)) (Ω*F₁ u (radius 0)/2) := by
  have ho := omega_pos
  rw [at_zero₁,radius_zero,R₂,coords,G₁,mul_comm u Ω]
  have he : Ω*(2*u*Real.sin (Ω*u)/Ω^3-4*(1-Real.cos (Ω*u))/Ω^4) =
      2*u*Real.sin (Ω*u)/Ω^2-4*(1-Real.cos (Ω*u))/Ω^3 := by field_simp
  rw [he]
  ring

theorem transition_zero (u z : ℝ) :
    transition 0 u z = coords (G₀ u (radius (z^2))) (Ω*F₀ u (radius (z^2))/2-u) := by
  simp [transition,mix,gap,coords,radius_base]

theorem transition_at_zero (u : ℝ) : transition 0 u 0 = R₀ u := by
  simp [transition_zero,R₀_eq]

theorem transition_identity (u z : ℝ) :
    transition 0 u z - (R₀ u + R₂ u*(z:ℂ)^2) =
    coords (G₀ u (radius (z^2)) - G₀ u (radius 0) - G₁ u (radius 0)*z^2)
      (Ω/2*(F₀ u (radius (z^2)) - F₀ u (radius 0) - F₁ u (radius 0)*z^2)) := by
  rw [transition_zero,R₀_eq,R₂_eq]
  unfold coords
  push_cast
  ring

theorem transition_bound {K C u : ℝ} (b : Bounded C K) (hu : |u| ≤ C) (z : ℝ) :
    ‖transition 0 u z - (R₀ u + R₂ u*(z:ℂ)^2)‖ ≤ (K+Ω/2*K)*z^4 := by
  have ho := omega_pos
  have hx := lower_nonpos.trans (sq_nonneg z)
  have hf := b.F_taylor hu hx lower_nonpos
  have hg := b.G_taylor hu hx lower_nonpos
  rw [sub_zero] at hf hg
  rw [transition_identity]
  apply (norm_coords _ _).trans
  rw [abs_mul,abs_of_pos (show 0 < Ω/2 by positivity)]
  apply (add_le_add hg (mul_le_mul_of_nonneg_left hf (by positivity))).trans
  exact le_of_eq (by ring)

end Rabi

/-- The off-diagonal response of the exact propagator at zero charge ratio. -/
theorem jump_uniform (C : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ u z : ℝ, |u| ≤ C →
    ‖Rabi.connection 0 u z 1 - (R₀ u + R₂ u*(z:ℂ)^2)‖ ≤ K*z^4 := by
  obtain ⟨K,b⟩ := Rabi.bounded C
  have := omega_pos
  have := b.pos
  refine ⟨K+Ω/2*K,by positivity,fun u z hu => ?_⟩
  rw [Rabi.off_diagonal (by norm_num : |(0:ℝ)| < 1)]
  exact Rabi.transition_bound b hu z

end Squeezing.ExchangeStar
