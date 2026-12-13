import Kpz.Profile.WaveUniformVariational
import Kpz.Profile.WaveUniformFlagLine
import Kpz.Profile.WaveUniformIsotropic

/-!
# Moving a single direction of a flag

Test both the larger projection and the annihilator of the smaller
one on the same line. The one-step loss is bounded by linear
statistics of the incoming line whose expectations are quadratic in
the step size. Thus summing along a path only costs its duration.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {P T U W : SquareMatrix n} {z : ℂ} {v : Ray n}

lemma variation_trace (hp : IsStarProjection P) (b : ℂ) :
    trace (variation P T b) = (-‖b‖^2 : ℂ)*trace (T*P) + (conj b - b) * trace (T*P) := by
  rw [variation,trace_sub,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    trace_mul_cycle P T P,hp.isIdempotentElem.eq,trace_mul_comm P T,
    mul_comm (conj b) b,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  ring

lemma variation_re (hp : IsStarProjection P) (ht : IsStarProjection T) (b : ℂ) :
    (trace (variation P T b)).re = -‖b‖^2 * scalar T P := by
  rw [variation_trace hp,screen_trace_real hp ht,← Complex.ofReal_pow,
    ← Complex.ofReal_neg,← Complex.ofReal_mul,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.conj_re]
  ring

lemma scalar_sub (A B C : SquareMatrix n) : scalar A (B-C) = scalar A B - scalar A C := by
  rw [scalar,scalar,scalar,Matrix.mul_sub,trace_sub,Complex.sub_re]

def changeTest (T U : SquareMatrix n) (j : Fin n) (z : ℂ) :=
  variation (screen U j.isLt) T (Complex.exp z - 1) +
  variation (1-screen U j.isLt.le) T (Complex.exp (conj (-z)) - 1)

def moveSize (z : ℂ) := ‖Complex.exp z - 1‖^2 + ‖Complex.exp (conj (-z)) - 1‖^2

lemma changeTest_trace (ht : IsStarProjection T) (h₁ : trace T = 1)
    (hu : Uᴴ*U=1) (j : Fin n) (z : ℂ) :
    -moveSize z ≤ (trace (changeTest T U j z)).re := by
  have h₂ := screen_star hu j.isLt
  have h₃ := (screen_star hu j.isLt.le).one_sub
  have h₄ := (bounded_overlap ht h₂).2
  have h₅ := (bounded_overlap ht h₃).2
  rw [h₁,Complex.one_re] at h₄ h₅
  rw [changeTest,trace_add,Complex.add_re,variation_re h₂ ht,variation_re h₃ ht,
    moveSize,neg_add]
  refine add_le_add ?_ ?_
  · simpa only [mul_one] using mul_le_mul_of_nonpos_left h₄
      (neg_nonpos.mpr (sq_nonneg ‖Complex.exp z - 1‖))
  simpa only [mul_one] using mul_le_mul_of_nonpos_left h₅
    (neg_nonpos.mpr (sq_nonneg ‖Complex.exp (conj (-z)) - 1‖))

private lemma absorb {P W : SquareMatrix n}
    (ha : W * (site v z * P) = site v z * P) :
    W * (update (Complex.exp z - 1) (v*vᴴ) * P) = update (Complex.exp z - 1) (v*vᴴ) * P := by
  rw [site,Matrix.smul_mul,Matrix.mul_smul] at ha
  exact smul_right_injective _ (Complex.exp_ne_zero _) ha

lemma changeTest_le (ht : IsStarProjection T) (hu : Uᴴ*U=1) (hw : Wᴴ*W=1)
    (j : Fin n) (hv : vᴴ*v=1) (ha : (Wᴴ*site v z*U).BlockTriangular id) :
    scalar T (slit U j) + scalar (changeTest T U j z) (v*vᴴ) ≤ scalar T (slit W j) := by
  have h₁ := trial_lower ht (screen_star hu _) (projection hv) (screen_star hw _)
    (absorb (screen_move hw ha j.isLt))
  have h₀ := screen_complement hu hw ha j.isLt.le
  have hi : (site v z)⁻¹ = site v (-z) :=
    Matrix.inv_eq_right_inv (by rw [site_add hv,add_neg_cancel,site_zero])
  rw [hi,site_adjoint] at h₀
  have h₂ := trial_lower ht (screen_star hu _).one_sub (projection hv) (screen_star hw _).one_sub
    (absorb h₀)
  rw [changeTest,scalar_comm _ (v*vᴴ),scalar_add,scalar_comm (v*vᴴ),scalar_comm (v*vᴴ)]
  rw [screen_step U,screen_step W,scalar_add,scalar_add] at h₁
  rw [screen_step U]
  rw [scalar_sub,scalar_sub] at h₂
  linarith only [h₁,h₂]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
