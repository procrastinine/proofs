module

public import Squeezing.FieldGroundMoment
public import Squeezing.FieldGroundTilt

@[expose] public section

/-!
# A lower bound for every perpendicular readout

Two uncertainty inequalities, one against each transverse component,
control the angle of a general readout to the mean spin. This works even
when the mean is tilted away from the applied field.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture FieldRotation SpinLimit
open scoped InnerProductSpace

variable {N : ℕ} {q m : ℝ} {ψ : Space N}

theorem spin_mean (u v w : ℝ) (ψ : Space N) :
    expval (spin u v w) ψ = u*expval (jx N) ψ + v*expval (jy N) ψ + w*expval (jz N) ψ := by
  rw [spin, transverse_split]
  change (inner ℂ ψ ((u:ℂ) • jx N ψ + ((v:ℂ) • jy N ψ + (w:ℂ) • jz N ψ))).re = _
  simp only [expval, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    add_assoc]

theorem spin_symmetric (N : ℕ) (u v w : ℝ) :
    (spin (N := N) u v w).toLinearMap.IsSymmetric :=
  (LinearMap.IsSymmetric.smul (Complex.conj_ofReal u) (x_symmetric N)).add
    (show (transverse N v w).toLinearMap.IsSymmetric from fun x y => transverse_symmetric v w x y)

private theorem readout_brackets (N : ℕ) (u v w : ℝ) :
    let A := spin (N := N) u v w
    A * jz N - jz N * A = ((1:ℂ)*Complex.I) • ((v:ℂ) • jx N - (u:ℂ) • jy N) ∧
    jy N * A - A * jy N = ((1:ℂ)*Complex.I) • ((w:ℂ) • jx N - (u:ℂ) • jz N) := by
  obtain ⟨hv,hw⟩ := transverse_brackets N v w
  dsimp only
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    have hq : jz N (jx N x) - jx N (jz N x) = Complex.I • jy N x :=
      congrArg (fun A : Op N => A x) (spin_algebra N).2.2
    have ht : transverse N v w (jz N x) - jz N (transverse N v w x) =
        ((v:ℂ)*Complex.I) • jx N x := congrArg (fun A : Op N => A x) hv
    change (u:ℂ) • jx N (jz N x) + transverse N v w (jz N x) -
      jz N ((u:ℂ) • jx N x + transverse N v w x) =
      ((1:ℂ)*Complex.I) • ((v:ℂ) • jx N x - (u:ℂ) • jy N x)
    rw [map_add, map_smul, sub_eq_iff_eq_add.mp hq, sub_eq_iff_eq_add.mp ht,
      one_mul, smul_add, smul_sub, smul_comm Complex.I (v:ℂ), smul_comm Complex.I (u:ℂ),
      ← smul_smul]
    abel
  · apply ContinuousLinearMap.ext
    intro x
    have hx : jx N (jy N x) - jy N (jx N x) = Complex.I • jz N x :=
      congrArg (fun A : Op N => A x) (spin_algebra N).1
    have ht : jy N (transverse N v w x) - transverse N v w (jy N x) =
        ((w:ℂ)*Complex.I) • jx N x := congrArg (fun A : Op N => A x) hw
    change jy N ((u:ℂ) • jx N x + transverse N v w x) -
      ((u:ℂ) • jx N (jy N x) + transverse N v w (jy N x)) =
      ((1:ℂ)*Complex.I) • ((w:ℂ) • jx N x - (u:ℂ) • jz N x)
    rw [map_add, map_smul, sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp ht,
      one_mul, smul_add, smul_sub, smul_comm Complex.I (w:ℂ), smul_comm Complex.I (u:ℂ),
      ← smul_smul]
    abel

private theorem difference_mean (A B : Op N) (u v : ℝ) (ψ : Space N) :
    expval ((u:ℂ) • A - (v:ℂ) • B) ψ = u*expval A ψ - v*expval B ψ := by
  change (inner ℂ ψ ((u:ℂ) • A ψ - (v:ℂ) • B ψ)).re = _
  simp only [expval, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]

theorem perpendicular_variance {u v w : ℝ} (hu : u^2+v^2+w^2=1)
    (hp : u*expval (jx N) ψ + v*expval (jy N) ψ + w*expval (jz N) ψ = 0) :
    (expval (jx N) ψ)^2 ≤ 4 * variance (spin u v w) ψ * (‖jy N ψ‖^2 + ‖jz N ψ‖^2) := by
  obtain ⟨hv,hw⟩ := readout_brackets N u v w
  have hs := spin_symmetric N u v w
  have h₁ := uncertainty _ _ _ hs (z_symmetric N) 1 (by simpa using! hv) ψ
  have h₂ := uncertainty _ _ _ (y_symmetric N) hs 1 (by simpa using! hw) ψ
  rw [difference_mean] at h₁ h₂
  rw [variance, expval_square hs, spin_mean, hp]
  let X := expval (jx N) ψ
  let Y := expval (jy N) ψ
  let Z := expval (jz N) ψ
  have he : (v*X-u*Y)^2 + (w*X-u*Z)^2 =
      X^2 + u^2 * (X^2+Y^2+Z^2) := by
    change u*X + v*Y + w*Z = 0 at hp
    linear_combination X^2 * hu - 2*u*X * hp
  have hpos : 0 ≤ u^2 * (X^2+Y^2+Z^2) := by positivity
  unfold X Y Z at he hpos
  linarith only [he,hpos,h₁,h₂]

theorem readout_cost (hw : squeezeWitness ψ q) :
    0 ≤ q ∧ N * (expval (jx N) ψ)^2 ≤
      4*q*((expval (jx N) ψ)^2+(expval (jy N) ψ)^2+(expval (jz N) ψ)^2) *
        (‖jy N ψ‖^2+‖jz N ψ‖^2) := by
  obtain ⟨hM,u,v,w,hu,hp,h⟩ := hw
  change (N:ℝ) * variance (spin u v w) ψ ≤ _ at h
  have hv := perpendicular_variance hu hp
  constructor
  · rw [variance, expval_square (spin_symmetric _ _ _ _), spin_mean, hp, zero_pow
      (by decide : 2 ≠ 0), sub_zero] at h
    exact nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ (N:ℝ)*‖spin u v w ψ‖^2).trans h) hM
  · linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_right h (show 0 ≤ ‖jy N ψ‖^2+‖jz N ψ‖^2 by positivity)]

theorem cost_floor (hn : 0 < (N:ℝ)) (hm : 0 < m) (hu : ‖ψ‖ = 1)
    (hx : m*N ≤ expval (jx N) ψ) (hw : squeezeWitness ψ q) :
    m^2*N ≤ 3*q*(‖jy N ψ‖^2+‖jz N ψ‖^2) := by
  obtain ⟨hq,h⟩ := readout_cost hw
  have haxis (A : Op N) (ha : ‖A‖ ≤ N/2) : (expval A ψ)^2 ≤ ((N:ℝ)/2)^2 := by
    rw [←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    refine (mean_le_norm A hu).trans ?_
    simpa only [hu, mul_one] using! (A.le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hQ : ‖jz N‖ ≤ N/2 := by rw [← PathQuench.transverse_z]; exact transverse_norm N 0 1 (by norm_num)
  have hM : (expval (jx N) ψ)^2+(expval (jy N) ψ)^2+(expval (jz N) ψ)^2 ≤ 3*((N:ℝ)/2)^2 := by
    linarith only [haxis (jx N) (jx_norm N), haxis (jz N) hQ,
      haxis (jy N) (transverse_norm N 1 0 (by norm_num))]
  have ht := mul_le_mul_of_nonneg_left hM
    (show 0 ≤ q*(‖jy N ψ‖^2+‖jz N ψ‖^2) by positivity)
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hn.ne')).mp
  linarith only [ht,h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) hn.le]

end Squeezing.FieldGround
