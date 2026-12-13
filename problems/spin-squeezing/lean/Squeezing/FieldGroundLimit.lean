module

public import Squeezing.FieldGroundLower

@[expose] public section

/-!
# Heisenberg bound for the full spin readout

The direction conjugate to a unit perpendicular readout is the cross
product of the mean and that readout. Its spin norm is bounded by N/2
times the length of the mean. The uncertainty inequality then gives the
inverse-volume lower bound at every nonzero contrast.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture FieldRotation SpinLimit
open scoped InnerProductSpace

variable {N : ℕ} {ψ : Space N} {q : ℝ}

theorem planar_angle (u v : ℝ) : ∃ θ r : ℝ,
    Real.cos θ*u-Real.sin θ*v = 0 ∧ Real.sin θ*u+Real.cos θ*v = r ∧ r^2 = u^2+v^2 := by
  let z := (⟨v,u⟩ : ℂ)
  have he : ‖z‖^2 = u^2+v^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [z]
    ring
  by_cases hz : z = 0
  · rw [hz,norm_zero] at he
    have hu : u = 0 := by nlinarith
    have hv : v = 0 := by nlinarith
    exact ⟨0,0,by simp [hu,hv],by simp [hu,hv],he⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨z.arg,‖z‖,?_,?_,he⟩
  · rw [Complex.cos_arg hz, Complex.sin_arg]
    change v / ‖z‖ * u - u / ‖z‖ * v = 0
    ring
  · rw [Complex.cos_arg hz, Complex.sin_arg]
    change u / ‖z‖ * u + v / ‖z‖ * v = ‖z‖
    field_simp
    linarith only [he]

theorem spin_unit_norm (u v w : ℝ) (ha : u^2+v^2+w^2=1) (ψ : Space N) :
    ‖spin u v w ψ‖ ≤ N/2 * ‖ψ‖ := by
  obtain ⟨θ,r,h₁,h₂,hr⟩ := planar_angle u v
  have hi (x : Space N) : ‖rot θ x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← norm_square, ← norm_square x, rot_inner]
  have h := spin_rotate θ u v w ψ
  rw [h₁,h₂,spin,zero_axis] at h
  rw [← hi (spin u v w ψ), ←h]
  refine ((transverse N r w).le_opNorm _).trans ?_
  rw [hi]
  exact mul_le_mul_of_nonneg_right (transverse_norm N r w (by linarith)) (norm_nonneg _)

theorem spin_components (N : ℕ) (u v w : ℝ) :
    spin (N:=N) u v w = (u:ℂ) • jx N + ((v:ℂ) • jy N + (w:ℂ) • jz N) := by
  rw [spin,transverse_split]
  rfl

theorem spin_homogeneous (u v w t : ℝ) (ψ : Space N) :
    spin (t*u) (t*v) (t*w) ψ = (t:ℂ) • spin u v w ψ := by
  simp only [spin_components, Complex.ofReal_mul, add_apply, smul_apply, smul_add,
    smul_smul]

theorem spin_norm (u v w : ℝ) (ψ : Space N) (hu : ‖ψ‖ = 1) :
    ‖spin u v w ψ‖^2 ≤ ((N:ℝ)/2)^2*(u^2+v^2+w^2) := by
  let r := Real.sqrt (u^2+v^2+w^2)
  have hr : r^2 = u^2+v^2+w^2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (u^2+v^2+w^2)) with hz | hp
  · change 0 = r at hz
    have h₁ : u = 0 := by nlinarith
    have h₂ : v = 0 := by nlinarith
    have h₃ : w = 0 := by nlinarith
    simp [h₁,h₂,h₃,spin_components]
  change 0 < r at hp
  have hv : (u/r)^2+(v/r)^2+(w/r)^2=1 := by field_simp; linarith
  have h := spin_unit_norm (u/r) (v/r) (w/r) hv ψ
  have he : spin u v w ψ = (r:ℂ) • spin (u/r) (v/r) (w/r) ψ := by
    rw [← spin_homogeneous, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  rw [hu,mul_one] at h
  rw [he,norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hr, mul_comm]
  gcongr

section Algebra
variable {R : Type*} [Ring R] [Algebra ℂ R]

private theorem cross_product (X Y Z : R) (u v w r s t : ℂ)
    (h₁ : X*Y-Y*X = Complex.I • Z) (h₂ : Y*Z-Z*Y = Complex.I • X)
    (h₃ : Z*X-X*Z = Complex.I • Y) :
    let A := u • X + (v • Y + w • Z)
    let B := r • X + (s • Y + t • Z)
    A*B-B*A = Complex.I • ((v*t-w*s) • X + ((w*r-u*t) • Y + (u*s-v*r) • Z)) := by
  dsimp only
  rw [smul_add, smul_add Complex.I, smul_comm Complex.I (v*t-w*s),
    smul_comm Complex.I (w*r-u*t), smul_comm Complex.I (u*s-v*r), ←h₁, ←h₂, ←h₃]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

end Algebra

theorem spin_bracket (N : ℕ) (u v w r s t : ℝ) :
    let A := spin (N := N) u v w
    let B := spin (N := N) r s t
    A*B-B*A = ((1:ℂ)*Complex.I) • spin (v*t-w*s) (w*r-u*t) (u*s-v*r) := by
  obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
  simp only [spin_components, one_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  exact cross_product _ _ _ _ _ _ _ _ _ h₁ h₂ h₃

/-- Sharp Heisenberg lower bound for any pure state and any admissible
laboratory direction, including a tilted mean. -/
theorem heisenberg (hu : ‖ψ‖ = 1) (hw : squeezeWitness ψ q) : 1 ≤ q*N := by
  obtain ⟨hm,u,v,w,ha,hp,h⟩ := hw
  let X := expval (jx N) ψ
  let Y := expval (jy N) ψ
  let Z := expval (jz N) ψ
  let S := X^2+Y^2+Z^2
  let r := Y*w-Z*v
  let s := Z*u-X*w
  let t := X*v-Y*u
  change u*X+v*Y+w*Z = 0 at hp
  change 0 < S at hm
  have hn : r^2+s^2+t^2 = S := by
    unfold r s t S
    linear_combination (X^2+Y^2+Z^2) * ha - (u*X+v*Y+w*Z) * hp
  have hc : (v*t-w*s)*X + (w*r-u*t)*Y + (u*s-v*r)*Z = S := by
    unfold r s t S
    linear_combination (X^2+Y^2+Z^2) * ha - (u*X+v*Y+w*Z) * hp
  have ht := uncertainty _ _ _ (spin_symmetric N u v w) (spin_symmetric N r s t)
    1 (by simpa using! spin_bracket N u v w r s t) ψ
  rw [spin_mean, hc] at ht
  have hb := spin_norm r s t ψ hu
  rw [hn] at hb
  change (N:ℝ) * variance (spin u v w) ψ ≤ q*S at h
  rw [variance, expval_square (spin_symmetric N u v w), spin_mean, hp, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at h
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_ne_zero hm.ne')).mp
  linarith only [ht, mul_le_mul_of_nonneg_left hb (sq_nonneg ‖spin u v w ψ‖),
    mul_le_mul_of_nonneg_right h (mul_nonneg (Nat.cast_nonneg N) hm.le)]

end Squeezing.FieldGround
