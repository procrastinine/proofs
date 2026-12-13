import Kpz.Profile.CoherentFrame

/-!
# A classical Lax factor and the extraction of its plane

A real rapidity and a positive width specify two conjugate roots.
At the lower root the Lax factor is a scalar multiple of the
orthogonal complement of the plane. Every other factor has a
quantitative lower bound from its scalar Hermitian part.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile

/-- Spectral parameters of a single classical row. -/
structure RowLabel where
  v : ℝ
  r : ℝ
  positive : 0 < r

namespace RowLabel

variable (a b : RowLabel) {d : Type} [DecidableEq d]

def lower : ℂ := -(a.v : ℂ) - Complex.I * a.r / 2

def upper : ℂ := -(a.v : ℂ) + Complex.I * a.r / 2

lemma lower_re : a.lower.re = -a.v := by simp [lower]

lemma upper_re : a.upper.re = -a.v := by simp [upper]

lemma root_gap : a.upper - a.lower = Complex.I * (a.r : ℂ) := by
  unfold upper lower
  ring

lemma norm_gap : ‖a.upper - a.lower‖ = a.r := by
  rw [root_gap, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos a.positive]

lemma root_ne : a.upper ≠ a.lower := by
  intro h
  have := a.norm_gap
  rw [h, sub_self, norm_zero] at this
  exact a.positive.ne this

/-- `L(z) = (z + v)I + i r(P - I/2)`, written using its two roots. -/
def factor (P : Matrix d d ℂ) (z : ℂ) : Matrix d d ℂ :=
  (z - a.upper) • (1 : Matrix d d ℂ) + (a.upper - a.lower) • P

lemma factor_linear (P : Matrix d d ℂ) (z : ℂ) :
    a.factor P z = z • (1 : Matrix d d ℂ) + a.factor P 0 := by
  simp only [factor, sub_smul, zero_smul]
  abel

lemma factor_lower (P : Matrix d d ℂ) : a.factor P a.lower = (a.lower - a.upper) • (1 - P) := by
  simp only [factor, smul_sub, ← neg_sub a.lower a.upper, neg_smul]
  abel

lemma factor_upper (P : Matrix d d ℂ) : a.factor P a.upper = (a.upper - a.lower) • P := by
  simp [factor]

lemma factor_sub (P Q : Matrix d d ℂ) (z : ℂ) :
    a.factor P z - a.factor Q z = (a.upper - a.lower) • (P - Q) := by
  rw [factor, factor, add_sub_add_left_eq_sub, smul_sub]

variable [Fintype d]

lemma hn_factor_sub (P Q : Matrix d d ℂ) (z : ℂ) :
    hn (a.factor P z - a.factor Q z) = a.r * hn (P - Q) := by
  rw [factor_sub, hn_smul, a.norm_gap]

lemma kill_plane {P : Matrix d d ℂ} (hP : IsStarProjection P) :
    a.factor P a.lower * P = 0 := by
  rw [factor_lower, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hP.isIdempotentElem.eq,
    sub_self, smul_zero]

lemma kill_complement {P : Matrix d d ℂ} (hP : IsStarProjection P) :
    a.factor P a.upper * (1 - P) = 0 := by
  rw [factor_upper, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hP.isIdempotentElem.eq,
    sub_self, smul_zero]

omit [DecidableEq d] in
private lemma trace_sandwich_im {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (A : Matrix d d ℂ) : (trace (Aᴴ * (P * A))).im = 0 := by
  have hs : Pᴴ = P := hP.isSelfAdjoint
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hs, Matrix.mul_assoc]

lemma hermitian_part {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (z : ℂ) (A : Matrix d d ℂ) :
    (trace (Aᴴ * (a.factor P z * A))).re = (z.re + a.v) * hn A ^ 2 := by
  rw [factor, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
    trace_self_im, trace_sandwich_im hP, Complex.sub_re, Complex.sub_re, a.lower_re,
    a.upper_re, hn_sq]
  ring

/-- A least singular value bound obtained without diagonalizing the factor. -/
lemma factor_lower_bound {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (z : ℂ) (A : Matrix d d ℂ) :
    |z.re + a.v| * hn A ≤ hn (a.factor P z * A) := by
  by_cases hA : hn A = 0
  · rw [hA, mul_zero]
    exact hn_nonneg _
  have h := (Complex.abs_re_le_norm _).trans (norm_trace_le A (a.factor P z * A))
  rw [a.hermitian_part hP, abs_mul, abs_of_nonneg (sq_nonneg (hn A)), hr_eq_hn, hr_eq_hn,
    sq, ← mul_assoc, mul_comm (hn A)] at h
  exact le_of_mul_le_mul_right h (lt_of_le_of_ne (hn_nonneg _) (Ne.symm hA))

lemma separated_bound {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (A : Matrix d d ℂ) :
    |b.v - a.v| * hn A ≤ hn (b.factor P a.lower * A) := by
  simpa only [a.lower_re, neg_add_eq_sub] using b.factor_lower_bound hP a.lower A

end RowLabel

namespace Scatter

variable {d : Type} [Fintype d] [DecidableEq d] {P Q : Matrix d d ℂ}

/-- Pullback to a subspace is a contraction in Hilbert–Schmidt norm. -/
lemma project_right_le (hP : IsStarProjection P) (A : Matrix d d ℂ) :
    hn (A * P) ≤ hn A := by
  have hs : Pᴴ = P := hP.isSelfAdjoint
  have he : hn (A * P) ^ 2 = (trace ((A * P)ᴴ * A)).re := by
    rw [hn_sq, conjTranspose_mul, hs, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
      hP.isIdempotentElem.eq]
  have h := re_trace_le (A * P) A
  nlinarith [hn_nonneg A]

/-- Two projections of equal rank are compared by the portion of one
plane that lies outside the other. -/
lemma plane_distance (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (htr : trace P = trace Q) :
    hn (P - Q) ^ 2 = 2 * hn ((1 - P) * Q) ^ 2 := by
  have hp : Pᴴ = P := hP.isSelfAdjoint
  have hq : Qᴴ = Q := hQ.isSelfAdjoint
  have hc : (1 - P)ᴴ = 1 - P := hP.one_sub.isSelfAdjoint
  have he : hn ((1 - P) * Q) ^ 2 = (trace Q).re - (trace (Q * P)).re := by
    rw [hn_sq, conjTranspose_mul, hq, hc, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P),
      hP.one_sub.isIdempotentElem.eq, ← Matrix.mul_assoc, trace_mul_cycle, hQ.isIdempotentElem.eq,
      Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re]
  rw [hn_sub_sq, he, hn_sq, hn_sq, hp, hq, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq, htr]
  ring

end Scatter
end Kpz.Profile
