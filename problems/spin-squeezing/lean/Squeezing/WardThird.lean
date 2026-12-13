module

public import Squeezing.WardCommutator

@[expose] public section

/-!
# The first and third spectral moments bound the noise from below

For an observable X in a ground vector, the first and third moments
are quadratic forms of the positive operator H−E on Xψ and [H,X]ψ.
Each is half the expectation of an iterated commutator. Ordinary and
energy Cauchy inequalities then bound the unweighted moment from below.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H X : V →L[ℂ] V} {E : ℝ} {ψ : V}

def Skew (T : V →L[ℂ] V) : Prop :=
  ∀ v w, inner ℂ (T v) w = -inner ℂ v (T w)

theorem skew_comm (hH : H.toLinearMap.IsSymmetric) (hX : X.toLinearMap.IsSymmetric) :
    Skew (comm H X) := by
  have hs (v w : V) : inner ℂ (H v) w = inner ℂ v (H w) := hH v w
  have ht (v w : V) : inner ℂ (X v) w = inner ℂ v (X w) := hX v w
  intro v w
  change inner ℂ (H (X v) - X (H v)) w = -inner ℂ v (H (X w) - X (H w))
  rw [inner_sub_left,inner_sub_right,hs,ht,ht,hs]
  abel

theorem Skew.comm_symmetric (hX : Skew X) (hH : H.toLinearMap.IsSymmetric) :
    (comm H X).toLinearMap.IsSymmetric := by
  have hs (v w : V) : inner ℂ (H v) w = inner ℂ v (H w) := hH v w
  intro v w
  change inner ℂ (H (X v) - X (H v)) w = inner ℂ v (H (X w) - X (H w))
  rw [inner_sub_left,inner_sub_right,hs,hX,hX,hs]
  abel

theorem Ground.transition (g : Ground H E ψ) (A : V →L[ℂ] V) :
    comm H A ψ = above H E (A ψ) := by
  change H (A ψ) - A (H ψ) = H (A ψ) - (E:ℂ) • A ψ
  rw [g.eigen,map_smul]

def third (H X : V →L[ℂ] V) := comm X (comm H (comm H (comm H X)))

theorem Ground.third_identity (g : Ground H E ψ) (hx : X.toLinearMap.IsSymmetric) :
    expval (third H X) ψ =
      2 * expval (above H E) (above H E (X ψ)) := by
  let B := above H E
  let A := comm H (comm H (comm H X))
  have hA : Skew A := skew_comm g.symmetric ((skew_comm g.symmetric hx).comm_symmetric g.symmetric)
  have hT : A ψ = B (B (B (X ψ))) := by
    unfold A B
    rw [g.transition,g.transition,g.transition]
  have hB (v w : V) : inner ℂ (B v) w = inner ℂ v (B w) :=
    above_symmetric g.symmetric E v w
  have hX (v w : V) : inner ℂ (X v) w = inner ℂ v (X w) := hx v w
  have hr : (inner ℂ (A ψ) (X ψ)).re = (inner ℂ (X ψ) (A ψ)).re :=
    inner_re_symm (𝕜:=ℂ) _ _
  change (inner ℂ ψ (X (A ψ) - A (X ψ))).re = 2*(inner ℂ (B (X ψ)) (B (B (X ψ)))).re
  have hz : inner ℂ ψ (A (X ψ)) = -inner ℂ (A ψ) (X ψ) := by rw [hA,neg_neg]
  rw [inner_sub_right,←hX ψ,hz,Complex.sub_re,
    Complex.neg_re,hr,hT,hB]
  ring

theorem moment_interpolation {B : V →L[ℂ] V} (hs : B.toLinearMap.IsSymmetric)
    (hb : ∀ v, 0 ≤ expval B v) (v : V) :
    (expval B v)^3 ≤ ‖v‖^4*expval B (B v) := by
  have hf := form_cauchy hs hb v (B v)
  rw [norm_square] at hf
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) hf 2
  rw [mul_pow,Real.sq_sqrt (hb _),Real.sq_sqrt (hb _)] at h₂
  have h₁ := pow_le_pow_left₀ (hb v) ((Complex.re_le_norm _).trans (norm_inner_le_norm v (B v))) 4
  by_cases h : expval B v = 0
  · rw [h,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (by positivity) (hb _)
  apply (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne (hb v) (Ne.symm h))).mp
  rw [mul_pow] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ‖v‖^4 by positivity)]

/-- The estimate is homogeneous in both the observable and the Hamiltonian.
For a perpendicular spin, the fourth power here is the squared variance. -/
theorem Ground.third_expectation (g : Ground H E ψ) (hx : X.toLinearMap.IsSymmetric) :
    (expval (comm X (comm H X)) ψ)^3 ≤ 4*‖X ψ‖^4*expval (third H X) ψ := by
  have hp (v : V) : 0 ≤ expval (above H E) v := by
    rw [above_form]
    exact sub_nonneg.mpr (g.minimum v)
  have ht := moment_interpolation (above_symmetric g.symmetric E) hp (X ψ)
  rw [double_commutator H X ψ E g.symmetric hx g.eigen,←above_form,g.third_identity hx]
  linarith only [ht]

theorem Ground.third_bound (g : Ground H E ψ) (hx : X.toLinearMap.IsSymmetric) :
    (expval (comm X (comm H X)) ψ)^3 ≤ 4*‖X ψ‖^4*‖third H X‖ := by
  refine (g.third_expectation hx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [g.unit,one_pow,mul_one] using! form_bound (third H X) ψ

end Squeezing.Ward
