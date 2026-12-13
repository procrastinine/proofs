module

public import Squeezing.MixedNoiseLongitudinal
public import Squeezing.GibbsSymmetry
public import Squeezing.MixedEvolution

@[expose] public section

/-!
# Raw moments under a common rotation about the charge axis

Averaging a pair of opposite rotations removes the terms odd in the
angle. Keeping the raw longitudinal second moment accounts for the
motion of the mean spin between realizations.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Conjecture FieldRotation GibbsSymmetry Mixed OAT
open scoped InnerProductSpace

variable {N n : ℕ} {w : Config (n+2) → ℝ} {p : ℝ}

theorem mean_add (ρ A B : Op N) : mean ρ (A+B) = mean ρ A + mean ρ B := by
  rw [mean,mul_add,trace_add,Complex.add_re]
  rfl

theorem mean_scale (ρ A : Op N) (c : ℝ) : mean ρ ((c:ℂ) • A) = c*mean ρ A := by
  rw [mean,mul_scalar,trace_smul,Complex.re_ofReal_mul]
  rfl

theorem mean_spin (ρ : Op N) (a u v : ℝ) :
    mean ρ (spin a u v) = a*mean ρ (jx N) + mean ρ (transverse N u v) := by
  rw [spin,mean_add,mean_scale]

theorem mean_squares (ρ : Op N) (a u v : ℝ) :
    mean ρ ((spin a u v)^2) + mean ρ ((spin (-a) u v)^2) =
      2*(a^2*mean ρ ((jx N)^2) + mean ρ ((transverse N u v)^2)) := by
  have he (z : ℝ) : mean ρ ((spin z u v)^2) =
      z^2*mean ρ ((jx N)^2) + z*mean ρ (jx N*transverse N u v) +
      (z*mean ρ (transverse N u v*jx N) + mean ρ ((transverse N u v)^2)) := by
    rw [spin,sq,add_mul,mul_add,mul_add,mean_add,mean_add,mean_add,
      scalar_mul,mul_scalar,scalar_mul,mul_scalar,mean_scale,mean_scale,mean_scale,mean_scale,
      sq,sq,sq]
    ring
  rw [he,he]
  ring

theorem rotated_readout (ρ : Op N) (θ : ℝ) {A B : Op N} (he : A*rot θ = rot θ*B) :
    mean (evolve (rot θ) ρ) A = mean ρ B := by
  have hu : star (rot θ) * (rot θ : Op N) = 1 := by
    apply element_ext
    intro x y
    rw [element,element,one_apply_eq_self,ContinuousLinearMap.star_eq_adjoint]
    change ⟪_,ContinuousLinearMap.adjoint (rot θ) (rot θ _)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,rot_inner]
  rw [mean,evolve,mul_assoc (rot θ) ρ,mul_assoc (rot θ),cyclic,
    mul_assoc ρ,mul_assoc ρ, mul_assoc _ A,he,←mul_assoc _ (rot θ),hu,one_mul]
  rfl

theorem spin_x (N : ℕ) : spin (N:=N) 1 0 0 = jx N := by
  rw [spin,HybridCasimir.transverse_split,Complex.ofReal_zero,Complex.ofReal_one,
    zero_smul ℂ (transverse N 1 0),zero_smul ℂ (jz N),one_smul ℂ (jx N),zero_add,add_zero]

theorem spin_plane (N : ℕ) (u v : ℝ) : spin (N:=N) 0 u v = transverse N u v := by
  rw [spin,Complex.ofReal_zero,zero_smul ℂ (jx N),zero_add]

theorem rotates_x (N : ℕ) (θ : ℝ) :
    jx N * rot θ = rot θ * spin (Real.cos θ) (-Real.sin θ) 0 := by
  apply ContinuousLinearMap.ext
  intro z
  have he := spin_rotate θ (Real.cos θ) (-Real.sin θ) 0 z
  rw [show Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1 by
    nlinarith only [Real.sin_sq_add_cos_sq θ],
    show Real.sin θ * Real.cos θ + Real.cos θ * -Real.sin θ = 0 by ring,spin_x] at he
  exact he

theorem rotates_plane (N : ℕ) (θ u v : ℝ) :
    transverse N u v * rot θ = rot θ * spin (Real.sin θ*u) (Real.cos θ*u) v := by
  apply ContinuousLinearMap.ext
  intro z
  have he := spin_rotate θ (Real.sin θ*u) (Real.cos θ*u) v z
  rw [show Real.cos θ*(Real.sin θ*u)-Real.sin θ*(Real.cos θ*u) = 0 by ring,
    show Real.sin θ*(Real.sin θ*u)+Real.cos θ*(Real.cos θ*u) = u by
      linear_combination u*(Real.sin_sq_add_cos_sq θ),spin_plane] at he
  exact he

theorem rotates_square (N : ℕ) (θ u v : ℝ) :
    (transverse N u v)^2 * rot θ = rot θ * (spin (Real.sin θ*u) (Real.cos θ*u) v)^2 := by
  rw [sq,sq,mul_assoc,rotates_plane,←mul_assoc,rotates_plane,mul_assoc]

theorem rotated_x (w : Config (n+2) → ℝ) (x θ : ℝ) :
    mean (evolve (rot θ) (mixture w x)) (jx (n+2)) =
      Real.cos θ * mean (mixture w x) (jx (n+2)) := by
  rw [rotated_readout _ _ (rotates_x _ _),mean_spin,mean_transverse,add_zero]

theorem rotated_plane (w : Config (n+2) → ℝ) (x θ u v : ℝ) :
    mean (evolve (rot θ) (mixture w x)) (transverse (n+2) u v) +
    mean (evolve (rot (-θ)) (mixture w x)) (transverse (n+2) u v) = 0 := by
  rw [rotated_readout _ _ (rotates_plane _ _ _ _),rotated_readout _ _ (rotates_plane _ _ _ _),
    mean_spin,mean_spin,mean_transverse,mean_transverse,Real.sin_neg]
  ring

theorem rotated_square (h : Signs w p) (x θ u v : ℝ) :
    mean (evolve (rot θ) (mixture w x)) ((transverse (n+2) u v)^2) +
    mean (evolve (rot (-θ)) (mixture w x)) ((transverse (n+2) u v)^2) =
      particles n/2 * (u^2+v^2 + ((n:ℝ)+1)*p^2*u^2/2 *
        (1-Real.cos (2*θ)*Real.cos (2*x)^n) + 2*Mixed.shear n p x*u*v*Real.cos θ) := by
  rw [rotated_readout _ _ (rotates_square _ _ _ _),
    rotated_readout _ _ (rotates_square _ _ _ _),Real.cos_neg,Real.sin_neg,neg_mul,
    mean_squares,longitudinal h]
  have he := h.covariance x (Real.cos θ*u) v
  rw [noise,mean_transverse,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  rw [he,Mixed.excess,Real.cos_two_mul' θ]
  linear_combination (particles n/2*u^2*(1+((n:ℝ)+1)*p^2/2)) * Real.sin_sq_add_cos_sq θ

end Squeezing.MixedNoise
