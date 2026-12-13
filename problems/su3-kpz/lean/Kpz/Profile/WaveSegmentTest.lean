import Kpz.Profile.WaveSegmentDrift

/-!
# A continuous growth test on all matrices
-/

noncomputable section

open Matrix Real MeasureTheory Filter Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne


open Square Square.Rotation Groups


namespace Rail


variable {n k : ℕ} {A : Operator n}

def volume (U : Rotation.Group n) (hk : k ≤ n) (A : Operator n) :=
  |sqVolume A (columns U.val hk)|

lemma volume_continuous (U : Rotation.Group n) (hk : k ≤ n) :
    Continuous (volume U hk) := by
  have h : Continuous (fun A : Operator n => A * columns U.val hk) :=
    continuous_id.matrix_mul continuous_const
  exact (Complex.continuous_re.comp
    (h.matrix_conjTranspose.matrix_mul h).matrix_det).abs

lemma volume_eq (U : Rotation.Group n) (hk : k ≤ n) (ha : A.det ≠ 0) :
    volume U hk A = ‖(principal hk ((advance A U).valᴴ * A * U.val)).det‖^2 := by
  have hu := unit (advance A U)
  rw [volume,sqVolume,move_columns hu (advance_tri ha U) hk,gram_mul,
    columns_iso hu hk,det_one,Complex.one_re,one_mul,abs_of_nonneg (sq_nonneg _)]

lemma diagonal_ne (U : Rotation.Group n) (j : Fin n) (ha : A.det ≠ 0) :
    ((advance A U).valᴴ * A * U.val) j j ≠ 0 :=
  upper_diag_ne (advance_tri ha U)
    (det_mul_ne (det_mul_ne (unit_det_adjoint (unit (advance A U))) ha) (unit_det (unit U))) j

lemma volume_pos (U : Rotation.Group n) (hk : k ≤ n) (ha : A.det ≠ 0) :
    0 < volume U hk A := by
  rw [volume_eq U hk ha]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ?_)
  exact (Matrix.IsUpperTriangular.det_ne_zero_iff
    (principal_upper (advance_tri ha U) hk)).mpr fun i => diagonal_ne U (Fin.castLE hk i) ha

/-- On matrices of determinant one this is the exact even moment of the
diagonal. The extra summand prevents singularities away from that locus. -/
def test (U : Rotation.Group n) (j : Fin n) (q : ℕ) (A : Operator n) :=
  (volume U j.isLt A / (volume U j.isLt.le A + ‖A.det - 1‖))^q

lemma test_nonneg (U : Rotation.Group n) (j : Fin n) (q : ℕ) (A : Operator n) :
    0 ≤ test U j q A := by unfold test volume; positivity

lemma test_continuous (U : Rotation.Group n) (j : Fin n) (q : ℕ) :
    Continuous (test U j q) := by
  apply Continuous.pow
  refine (volume_continuous U j.isLt).div ((volume_continuous U j.isLt.le).add
    (continuous_id.matrix_det.sub continuous_const).norm) ?_
  intro A
  by_cases hd : A.det = 1
  · exact (add_pos_of_pos_of_nonneg
      (volume_pos U j.isLt.le (hd ▸ one_ne_zero)) (norm_nonneg _)).ne'
  exact (add_pos_of_nonneg_of_pos (abs_nonneg _)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hd))).ne'

lemma ratio_pow (U : Rotation.Group n) (j : Fin n) (q : ℕ) (ha : A.det ≠ 0) :
    (volume U j.isLt A / volume U j.isLt.le A)^q =
      exp (2*q*growth U j A) := by
  have hm : volume U j.isLt A = volume U j.isLt.le A *
      ‖((advance A U).valᴴ * A * U.val) j j‖^2 := by
    rw [volume_eq U _ ha,volume_eq U _ ha,principal_det_next (advance_tri ha U),norm_mul,mul_pow]
  rw [hm,mul_div_cancel_left₀ _ (volume_pos U _ ha).ne',growth,diagonalLog]
  rw [show 2*(q:ℝ) = ((2*q:ℕ) : ℝ) by push_cast; rfl,exp_nat_mul,
    exp_log (norm_pos_iff.mpr (diagonal_ne U j ha)),pow_mul]

lemma test_le (U : Rotation.Group n) (j : Fin n) (q : ℕ) (ha : A.det ≠ 0) :
    test U j q A ≤ exp (2*q*growth U j A) := by
  rw [← ratio_pow U j q ha]
  exact pow_le_pow_left₀ (by unfold volume; positivity)
    (div_le_div_of_nonneg_left (abs_nonneg _) (volume_pos U _ ha)
      (le_add_of_nonneg_right (norm_nonneg _))) _

lemma test_eq (U : Rotation.Group n) (j : Fin n) (q : ℕ) (ha : A.det = 1) :
    test U j q A = exp (2*q*growth U j A) := by
  rw [test,ha,sub_self,norm_zero,add_zero,ratio_pow U j q (show A.det ≠ 0 by rw [ha]; simp)]

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
