module

public import Squeezing.FieldGroundAligned

@[expose] public section

/-!
# A necessary fluctuation for an arbitrary squeezing witness

Choosing the conjugate direction by taking the cross product with
the full spin mean makes its commutator proportional to the squared
mean length. The same factor occurs in the readout cost and cancels.
This gives a bound even for a sequence with vanishing contrast.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture FieldRotation SpinLimit
  HybridCasimir
open scoped InnerProductSpace

variable {N : ℕ} {ψ : Space N} {q p : ℝ}

theorem readout_mono (hw : squeezeWitness ψ q) (hp : q ≤ p) : squeezeWitness ψ p := by
  obtain ⟨hm,u,v,w,ha,hx,h⟩ := hw
  exact ⟨hm,u,v,w,ha,hx,h.trans (mul_le_mul_of_nonneg_right hp hm.le)⟩

theorem spin_cauchy (r s t : ℝ) (x y z : Space N) :
    ‖(r:ℂ) • x + ((s:ℂ) • y + (t:ℂ) • z)‖^2 ≤
      (r^2+s^2+t^2)*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have ht := (norm_add_le ((r:ℂ) • x) ((s:ℂ) • y+(t:ℂ) • z)).trans
    (add_le_add (le_refl _) (norm_add_le _ _))
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs] at ht
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  have h₁ := sq_nonneg (|r| *‖y‖-|s| *‖x‖)
  have h₂ := sq_nonneg (|r| *‖z‖-|t| *‖x‖)
  have h₃ := sq_nonneg (|s| *‖z‖-|t| *‖y‖)
  simp only [sub_sq,add_sq,mul_pow,sq_abs] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

def meanLengthSq (ψ : Space N) : ℝ :=
  (expval (jx N) ψ)^2+(expval (jy N) ψ)^2+(expval (jz N) ψ)^2

theorem centered_axis (A : Op N) (hu : ‖ψ‖=1) :
    ‖A ψ - ((expval A ψ:ℝ):ℂ) • ψ‖^2 = ‖A ψ‖^2-(expval A ψ)^2 := by
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,hu,mul_one,sq_abs,
    inner_re_symm (𝕜:=ℂ),inner_smul_left,Complex.conj_ofReal]
  change ‖A ψ‖^2 - 2*((((expval A ψ:ℝ):ℂ) * inner ℂ ψ (A ψ)).re) + (expval A ψ)^2 = _
  rw [Complex.re_ofReal_mul]
  unfold expval
  ring

theorem perpendicular_casimir (r s t : ℝ) (hu : ‖ψ‖=1)
    (hp : r*expval (jx N) ψ+s*expval (jy N) ψ+t*expval (jz N) ψ=0) :
    ‖spin r s t ψ‖^2 ≤
      (r^2+s^2+t^2)*(expval (casimir N) ψ - meanLengthSq ψ) := by
  let center := fun A : Op N => A ψ - ((expval A ψ:ℝ):ℂ) • ψ
  have he : spin r s t ψ = (r:ℂ) • center (jx N) +
      ((s:ℂ) • center (jy N) + (t:ℂ) • center (jz N)) := by
    have h : ((r:ℂ)*(expval (jx N) ψ:ℂ)) • ψ +
        (((s:ℂ)*(expval (jy N) ψ:ℂ)) • ψ + ((t:ℂ)*(expval (jz N) ψ:ℂ)) • ψ) = 0 := by
      rw [←add_smul,←add_smul,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_mul,
        ←Complex.ofReal_add,←Complex.ofReal_add,←add_assoc,hp,Complex.ofReal_zero,zero_smul]
    simp only [spin_components,add_apply,smul_apply,center,smul_sub,smul_smul]
    conv_lhs => rw [←sub_zero (a:=(r:ℂ) • jx N ψ + ((s:ℂ) • jy N ψ + (t:ℂ) • jz N ψ)),←h]
    abel
  rw [he]
  refine (spin_cauchy _ _ _ _ _ _).trans_eq ?_
  unfold center
  rw [centered_axis _ hu,centered_axis _ hu,centered_axis _ hu,casimir_form,meanLengthSq,jy]
  ring

/-- A lower bound on the sum of the three spin variances. There is no
restriction on the direction or magnitude of the nonzero spin mean. -/
theorem readout_fluctuation (hu : ‖ψ‖=1) (hw : squeezeWitness ψ q) :
    N ≤ 4*q*(expval (casimir N) ψ - meanLengthSq ψ) := by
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
  rw [spin_mean,hc] at ht
  have hb := perpendicular_casimir r s t hu (by
    change r*X+s*Y+t*Z=0
    unfold r s t
    ring)
  rw [hn] at hb
  change (N:ℝ) * variance (spin u v w) ψ ≤ q*S at h
  rw [variance,expval_square (spin_symmetric N u v w),spin_mean,hp,zero_pow (by decide : 2 ≠ 0),
    sub_zero] at h
  have hv : 0 ≤ expval (casimir N) ψ - meanLengthSq ψ :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hb) hm
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hm)).mp
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (N:ℝ)*‖spin u v w ψ‖^2 by positivity),
    mul_le_mul_of_nonneg_right h (mul_nonneg hm.le hv)]

theorem readout_order (hu : ‖ψ‖=1) (hw : squeezeWitness ψ q) :
    N ≤ 4*q*expval (casimir N) ψ := by
  have hq := (readout_cost hw).1
  exact (readout_fluctuation hu hw).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold meanLengthSq; positivity))
      (by positivity))

end Squeezing.FieldGround
