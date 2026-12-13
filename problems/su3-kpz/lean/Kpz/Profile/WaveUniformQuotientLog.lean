import Kpz.Profile.WaveUniformRayLaw

/-!
# Reading the quotient from the triangular factor

For a transported frame the determinant of a leading principal
minor is the volume change of the corresponding plane. Taking
successive differences recovers the single-step increment directly
from the diagonal of the triangular factor.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n k : ℕ} {U W A B : SquareMatrix n} {v : Ray n} {z : ℂ}

def diagonalLog (A : SquareMatrix n) (j : Fin n) := log ‖A j j‖

lemma upper_diag_mul (ha : A.BlockTriangular id) (hb : B.BlockTriangular id) (j : Fin n) :
    (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hi|hi
    · rw [ha (show id i < id j from hi),zero_mul]
    rw [hb (show id j < id i from hi),mul_zero]
  simp

lemma upper_diag_ne (ha : A.BlockTriangular id) (hn : A.det ≠ 0) (j : Fin n) :
    A j j ≠ 0 := (Matrix.IsUpperTriangular.det_ne_zero_iff ha).mp hn j

lemma diagonalLog_mul (ha : A.BlockTriangular id) (ha' : A.det ≠ 0)
    (hb : B.BlockTriangular id) (hb' : B.det ≠ 0) (j : Fin n) :
    diagonalLog (A*B) j = diagonalLog A j + diagonalLog B j := by
  rw [diagonalLog,diagonalLog,diagonalLog,upper_diag_mul ha hb,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (upper_diag_ne ha ha' j))
      (norm_ne_zero_iff.mpr (upper_diag_ne hb hb' j))]

lemma principal_upper (ha : A.BlockTriangular id) (hk : k ≤ n) :
    (principal hk A).BlockTriangular id :=
  fun i j h => ha (show id (Fin.castLE hk j) < id (Fin.castLE hk i) from h)

lemma principal_det_next (ha : A.BlockTriangular id) (j : Fin n) :
    (principal j.isLt A).det = (principal j.isLt.le A).det * A j j := by
  rw [det_of_isUpperTriangular (principal_upper ha j.isLt),
    det_of_isUpperTriangular (principal_upper ha j.isLt.le),Fin.prod_univ_castSucc]
  rfl

lemma screen_mass (U : SquareMatrix n) (hk : k ≤ n) (v : Ray n) :
    scalar (screen U hk) (v*vᴴ) = mass v (columns U hk) := by
  have h := mass_gram v (columns U hk)
  rw [scalar,screen,trace_mul_cycle',Matrix.mul_assoc (columns U hk),
    ← Matrix.mul_assoc vᴴ]
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  rw [trace,Fin.sum_univ_one,diag_apply,h,Complex.ofReal_re]

lemma principal_log (hu : Uᴴ*U=1) (hw : Wᴴ*W=1) (hv : vᴴ*v=1)
    (ha : (Wᴴ*site v z*U).BlockTriangular id) (hk : k ≤ n) :
    2*log ‖(principal hk (Wᴴ*site v z*U)).det‖ =
      k*(-(2/n:ℝ)*z.re) + 2*logStretch z.re (scalar (screen U hk) (v*vᴴ)) := by
  have he := site_volume hv (columns_iso hu hk) z
  have ht := stretch_pos ⟨mass_nonneg v _,mass_le hv (columns_iso hu hk)⟩ z.re
  rw [sqVolume,move_columns hw ha hk,gram_mul,columns_iso hw,det_one,Complex.one_re,one_mul] at he
  have hp := congrArg Real.log he
  rw [Real.log_pow,Real.log_mul (by positivity) ht.ne',Real.log_pow,Real.log_exp] at hp
  rw [screen_mass,logStretch]
  push_cast at hp
  linarith only [hp]

theorem diagonalLog_increment (hu : Uᴴ*U=1) (hw : Wᴴ*W=1) (hv : vᴴ*v=1)
    (ha : (Wᴴ*site v z*U).BlockTriangular id) (j : Fin n) {L : Line n} (hl : L.val=v*vᴴ) :
    diagonalLog (Wᴴ*site v z*U) j = increment z.re U j L := by
  have hd : (Wᴴ*site v z*U).det ≠ 0 :=
    by rw [det_mul,det_mul,site_det (Nat.zero_lt_of_lt j.isLt) hv z,mul_one]
       exact mul_ne_zero (unit_det_adjoint hw) (unit_det hu)
  have hp : (principal j.isLt.le (Wᴴ*site v z*U)).det ≠ 0 :=
    (Matrix.IsUpperTriangular.det_ne_zero_iff (principal_upper ha j.isLt.le)).mpr
      (fun i => upper_diag_ne ha hd (Fin.castLE _ i))
  have h₁ := principal_log hu hw hv ha j.isLt
  have h₂ := principal_log hu hw hv ha j.isLt.le
  rw [principal_det_next ha,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hp)
    (norm_ne_zero_iff.mpr (upper_diag_ne ha hd j)),Nat.cast_succ] at h₁
  rw [diagonalLog,increment,hl]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
