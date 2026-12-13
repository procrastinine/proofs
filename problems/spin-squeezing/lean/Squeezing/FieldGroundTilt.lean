module

public import Squeezing.FieldGroundSpin

@[expose] public section

/-!
# A readout perpendicular to the exact magnetization

A state with bounded axial second moment need not have zero axial mean.
A small tilt restores exact orthogonality while keeping the variance bounded.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert ChainOperators
open scoped InnerProductSpace

variable {N : ℕ}

theorem mean_le_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →L[ℂ] V) {v : V} (hu : ‖v‖ = 1) : |expval A v| ≤ ‖A v‖ := calc
  _ ≤ ‖inner ℂ v (A v)‖ := Complex.abs_re_le_norm _
  _ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm _ _
  _ = _ := by rw [hu, one_mul]

theorem x_norm {v : Space N} (hu : ‖v‖ = 1) : ‖jx N v‖ ≤ N/2 := by
  simpa only [hu, mul_one] using! ((jx N).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (jx_norm N) (norm_nonneg v))

theorem xz_axis (N : ℕ) (u w : ℝ) :
    (u : ℂ) • jx N + transverse N 0 w = (u : ℂ) • jx N + (w : ℂ) • jz N := by
  rw [HybridCasimir.transverse_split]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, Complex.ofReal_zero, zero_smul, zero_add]

theorem xz_variance (u w : ℝ) (v : Space N) :
    variance ((u : ℂ) • jx N + transverse N 0 w) v ≤
      (|u| * ‖jx N v‖ + |w| * ‖jz N v‖)^2 := by
  rw [xz_axis]
  let A := (u : ℂ) • jx N + (w : ℂ) • jz N
  have hs : A.toLinearMap.IsSymmetric :=
    (LinearMap.IsSymmetric.smul (Complex.conj_ofReal u) (x_symmetric N)).add
      (LinearMap.IsSymmetric.smul (Complex.conj_ofReal w) (z_symmetric N))
  change variance A v ≤ _
  rw [variance, expval_square hs]
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  change ‖(u : ℂ) • jx N v + (w : ℂ) • jz N v‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- An explicit coefficient in the Heisenberg bound, with m a lower
bound on the X mean per spin and R an upper bound on the rms charge. -/
def tiltCost (m R : ℝ) : ℝ := (R/(2*m)+R)^2 / m^2

theorem tilted_witness {ψ : Space N} {m R : ℝ}
    (hN : 0 < (N:ℝ)) (hm : 0 < m) (hu : ‖ψ‖ = 1)
    (hx : m*N ≤ expval (jx N) ψ) (hz : ‖jz N ψ‖ ≤ R) :
    Conjecture.squeezeWitness ψ (tiltCost m R / N) := by
  let x := expval (jx N) ψ
  let z := expval (jz N) ψ
  let y := expval (Conjecture.jy N) ψ
  let r := Real.sqrt (x^2 + z^2)
  have hx0 : 0 < x := (mul_pos hm hN).trans_le hx
  have hr : r^2 = x^2 + z^2 := Real.sq_sqrt (by positivity)
  have hxr : x ≤ r := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (Real.sqrt_nonneg _) (by rw [hr]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hr0 : 0 < r := hx0.trans_le hxr
  have hu' : |(-z)/r| * ‖jx N ψ‖ ≤ R/(2*m) := calc
    _ = |z|/r * ‖jx N ψ‖ := by rw [abs_div, abs_neg, abs_of_pos hr0]
    _ ≤ (R/r) * (N/2) := mul_le_mul (div_le_div_of_nonneg_right
      ((mean_le_norm (jz N) hu).trans hz) hr0.le) (x_norm hu) (norm_nonneg _)
      (div_nonneg ((norm_nonneg _).trans hz) hr0.le)
    _ ≤ _ := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left (hx.trans hxr) ((norm_nonneg _).trans hz)]
  have hw' : |x/r| * ‖jz N ψ‖ ≤ R := calc
    _ ≤ 1 * ‖jz N ψ‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [abs_of_pos (div_pos hx0 hr0), div_le_iff₀ hr0, one_mul]
      exact hxr
    _ ≤ _ := by simpa using! hz
  have hV := (xz_variance (-z/r) (x/r) ψ).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add hu' hw') 2)
  have hM : (m*N)^2 ≤ x^2+y^2+z^2 := by
    have h := pow_le_pow_left₀ (mul_pos hm hN).le hx 2
    change _ ≤ x^2 at h
    linarith [sq_nonneg y, sq_nonneg z]
  change 0 < x^2+y^2+z^2 ∧ _
  refine ⟨by positivity, -z/r, 0, x/r, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · change -z/r*x + 0*y + x/r*z = 0
    ring
  · apply (mul_le_mul_of_nonneg_left hV hN.le).trans
    change (N:ℝ) * (R/(2*m)+R)^2 ≤ tiltCost m R / N * (x^2 + y^2 + z^2)
    unfold tiltCost
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg R)]

end Squeezing.FieldGround
