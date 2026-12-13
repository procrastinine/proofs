import Kpz.Profile.ScatterStability

/-!
# An explicit two-factor exchange

For `X = ir₁(P - I/2)` and `Y = ir₂(Q - I/2)` the matrix
`G = (v₁-v₂)I + X + Y` intertwines the two orders. Distinct
rapidities make it invertible. The positive matrix `Gᴴ G` commutes
with both planes because the squares of `X` and `Y` are scalar.
Consequently the simultaneous similarity by `G` acts on these two
planes as a simultaneous unitary conjugation.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile

variable {d : Type} [Fintype d] [DecidableEq d]

namespace RowLabel

variable (a : RowLabel) {P : Matrix d d ℂ}

/-- Scalar polynomial for the product with the complementary factor. -/
def scalar (z : ℂ) : ℂ := (z - a.upper) * (z - a.lower)

lemma factor_complement (hP : IsStarProjection P) (z : ℂ) :
    a.factor P z * a.factor (1 - P) z = a.scalar z • (1 : Matrix d d ℂ) := by
  unfold factor scalar
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, hP.isIdempotentElem.eq]
  module

lemma complement_factor (hP : IsStarProjection P) (z : ℂ) :
    a.factor (1 - P) z * a.factor P z = a.scalar z • (1 : Matrix d d ℂ) := by
  simpa only [sub_sub_cancel] using a.factor_complement hP.one_sub z

lemma isUnit_factor (hP : IsStarProjection P) {z : ℂ} (hz : z.re ≠ -a.v) :
    IsUnit (a.factor P z) := by
  have hu : z ≠ a.upper := fun e => hz (by rw [e, a.upper_re])
  have hl : z ≠ a.lower := fun e => hz (by rw [e, a.lower_re])
  have hs : a.scalar z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hl)
  apply IsUnit.of_mul_eq_one ((a.scalar z)⁻¹ • a.factor (1 - P) z)
  rw [Matrix.mul_smul, a.factor_complement hP, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- The skew-adjoint part of the constant coefficient. -/
def skew (P : Matrix d d ℂ) : Matrix d d ℂ :=
  (Complex.I * (a.r : ℂ)) • (P - (1 / 2 : ℂ) • (1 : Matrix d d ℂ))

lemma factor_skew (P : Matrix d d ℂ) (z : ℂ) :
    a.factor P z = (z + (a.v : ℂ)) • (1 : Matrix d d ℂ) + a.skew P := by
  unfold factor upper lower skew
  module

lemma skew_adjoint (hP : IsStarProjection P) : (a.skew P)ᴴ = -a.skew P := by
  have hp : Pᴴ = P := hP.isSelfAdjoint
  simp [skew, conjTranspose_smul, hp]

lemma skew_complement (P : Matrix d d ℂ) : a.skew (1 - P) = -a.skew P := by
  unfold skew
  module

lemma skew_sq (hP : IsStarProjection P) :
    a.skew P * a.skew P = ((Complex.I * (a.r : ℂ)) ^ 2 / 4) • (1 : Matrix d d ℂ) := by
  unfold skew
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hP.isIdempotentElem.eq]
  module

lemma commutes_plane {R : Matrix d d ℂ} (h : Commute R (a.skew P)) : Commute R P := by
  have he : P = (Complex.I * (a.r : ℂ))⁻¹ • a.skew P + (1 / 2 : ℂ) • (1 : Matrix d d ℂ) := by
    have hr : (a.r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.positive.ne'
    rw [skew, smul_smul, inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hr), one_smul,
      sub_add_cancel]
  exact he.symm ▸ (h.smul_right _).add_right ((Commute.one_right R).smul_right _)

end RowLabel

namespace Scatter

variable (a b : RowLabel) {P Q : Matrix d d ℂ}

/-- The same matrix conjugates both planes. -/
def turn (P Q : Matrix d d ℂ) : Matrix d d ℂ :=
  ((a.v : ℂ) - b.v) • (1 : Matrix d d ℂ) + (a.skew P + b.skew Q)

lemma turn_eq (P Q : Matrix d d ℂ) (z : ℂ) :
    turn a b P Q = a.factor P z - b.factor (1 - Q) z := by
  rw [a.factor_skew, b.factor_skew, b.skew_complement, turn]
  module

/-- A direct polynomial identity for the whole spectral parameter. -/
lemma turn_intertwines (P : Matrix d d ℂ) (hQ : IsStarProjection Q) (z : ℂ) :
    turn a b P Q * (b.factor Q z * a.factor P z) =
      a.factor P z * b.factor Q z * turn a b P Q := by
  rw [turn_eq a b P Q z, Matrix.sub_mul, Matrix.mul_sub,
    ← Matrix.mul_assoc (b.factor (1 - Q) z), b.complement_factor hQ,
    Matrix.mul_assoc (a.factor P z) (b.factor Q z) (b.factor (1 - Q) z),
    b.factor_complement hQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]

lemma turn_hermitian_part (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (A : Matrix d d ℂ) :
    (trace (Aᴴ * (turn a b P Q * A))).re = (a.v - b.v) * hn A ^ 2 := by
  rw [turn_eq a b P Q 0, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re,
    a.hermitian_part hP, b.hermitian_part hQ.one_sub, Complex.zero_re]
  ring

lemma turn_isUnit (hne : a.v ≠ b.v) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsUnit (turn a b P Q) := by
  have h : Function.Injective (LinearMap.mulLeft ℂ (turn a b P Q)) := by
    intro A B he
    have hzero : turn a b P Q * (A - B) = 0 := by
      rw [Matrix.mul_sub, sub_eq_zero]
      exact he
    have ht := turn_hermitian_part a b hP hQ (A - B)
    rw [hzero, Matrix.mul_zero, trace_zero, Complex.zero_re] at ht
    exact sub_eq_zero.mp (hn_eq_zero (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ht.symm).resolve_left (sub_ne_zero.mpr hne))))
  obtain ⟨V, hV⟩ := (LinearMap.injective_iff_surjective.mp h) 1
  exact IsUnit.of_mul_eq_one V hV

private lemma sum_square_commutes (X Y : Matrix d d ℂ)
    (hX : Commute (X * X) Y) (hY : Commute (Y * Y) X) :
    Commute ((X + Y) * (X + Y)) X := by
  show _ * X = X * _
  calc
    _ = X * ((X + Y) * (X + Y)) + (Y * (X * X) - X * X * Y) +
        (Y * Y * X - X * (Y * Y)) := by noncomm_ring
    _ = _ := by rw [hX.eq, hY.eq, sub_self, sub_self, add_zero, add_zero]

lemma turn_gram_commutes (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    Commute ((turn a b P Q)ᴴ * turn a b P Q) P ∧
    Commute ((turn a b P Q)ᴴ * turn a b P Q) Q := by
  let c := (a.v : ℂ) - b.v
  let S := a.skew P + b.skew Q
  have hc : star c = c := by simp [c]
  have hs : Sᴴ = -S := by
    unfold S
    rw [conjTranspose_add, a.skew_adjoint hP, b.skew_adjoint hQ]
    abel
  have he : (turn a b P Q)ᴴ * turn a b P Q = c ^ 2 • (1 : Matrix d d ℂ) - S * S := by
    change (c • (1 : Matrix d d ℂ) + S)ᴴ * (c • (1 : Matrix d d ℂ) + S) = _
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hc, hs]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul]
    module
  have hx : Commute (a.skew P * a.skew P) (b.skew Q) := by
    rw [a.skew_sq hP]
    exact (Commute.one_left _).smul_left _
  have hy : Commute (b.skew Q * b.skew Q) (a.skew P) := by
    rw [b.skew_sq hQ]
    exact (Commute.one_left _).smul_left _
  have hp : Commute (S * S) P := a.commutes_plane (sum_square_commutes _ _ hx hy)
  have hq : Commute (S * S) Q := by
    unfold S
    rw [add_comm]
    exact b.commutes_plane (sum_square_commutes _ _ hy hx)
  rw [he]
  exact ⟨((Commute.one_left _).smul_left _).sub_left hp,
    ((Commute.one_left _).smul_left _).sub_left hq⟩

end Scatter
end Kpz.Profile
