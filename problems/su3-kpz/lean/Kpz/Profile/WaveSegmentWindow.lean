import Kpz.Profile.WaveSegmentMap
import Kpz.Profile.WaveSquareFullRanks
import Kpz.Profile.WaveSquareInsert

/-!
# Transport of a quotient and its first column
-/

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

namespace Portion

variable {n k r l a : ℕ} {U V : Group n} {A : Operator n} {W : Matrix (Fin n) (Fin k) ℂ}

lemma column_upper (U : Group n) (j : Fin n) (hr : r ≤ n) (hj : j.val < r) :
    screen U.val hr *ᵥ U.val.col j = U.val.col j := by
  have hu : screen U.val hr * columns U.val hr = columns U.val hr := by
    rw [screen,Matrix.mul_assoc,columns_iso (unit U),Matrix.mul_one]
  exact congrArg (fun Z => Matrix.col Z ⟨j.val,hj⟩) hu

lemma column_lower (U : Group n) (j : Fin n) :
    screen U.val j.isLt.le *ᵥ U.val.col j = 0 := by
  have he := column_upper U j j.isLt (lt_add_one j.val)
  have hh : slit U.val j *ᵥ U.val.col j = U.val.col j := by
    have hx : slit U.val j * axis U.val j = axis U.val j := by
      rw [slit,Matrix.mul_assoc,axis_unit (unit U),Matrix.mul_one]
    exact congrArg (fun Z => Matrix.col Z 0) hx
  rw [screen_step,add_mulVec,hh] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

lemma column_layer (U : Group n) (j : Fin n) (hr : r ≤ n) (hj : j.val < r) :
    layer U j.isLt.le hr *ᵥ U.val.col j = U.val.col j := by
  rw [layer,sub_mulVec,column_upper _ _ _ hj,column_lower,sub_zero]

lemma supported (ha : A.det ≠ 0) (U : Group n) (hl : l ≤ n) {v : Fin n → ℂ}
    (hv : screen U.val hl *ᵥ v = v) :
    screen (advance A U).val hl *ᵥ A *ᵥ v = A *ᵥ v := by
  have he := congrArg (fun Z => Z *ᵥ v) (screen_move (unit _) (advance_tri ha U) hl)
  simpa only [← mulVec_mulVec,hv] using he

lemma advance_le (ha : A.det ≠ 0) (hl : l ≤ n) (he : screen U.val hl = screen V.val hl) :
    screen (advance A U).val hl * screen (advance A V).val hl =
      screen (advance A V).val hl := by
  have hr := screen_move (unit V) (reverse_tri (advance_tri ha V)) hl
  rw [← he] at hr
  have hm := move_supported (advance_tri ha U) hr
  rwa [← Matrix.mul_assoc A,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.one_mul] at hm

lemma advance_eq (ha : A.det ≠ 0) (hl : l ≤ n) (he : screen U.val hl = screen V.val hl) :
    screen (advance A U).val hl = screen (advance A V).val hl := by
  have hx := congrArg Matrix.conjTranspose (advance_le ha hl he.symm)
  rw [conjTranspose_mul,screen_adjoint,screen_adjoint] at hx
  exact hx.symm.trans (advance_le ha hl he)

lemma layer_col (ha : A.det ≠ 0) (j : Fin n) (hr : r ≤ n)
    (hp : screen U.val j.isLt.le = screen V.val j.isLt.le)
    (hx : layer U j.isLt.le hr *ᵥ V.val.col j = V.val.col j) :
    forward A U j.isLt.le hr *ᵥ V.val.col j =
      slit (advance A V).val j *ᵥ A *ᵥ V.val.col j := by
  have hy : screen U.val hr *ᵥ V.val.col j = V.val.col j := by
    rwa [layer,sub_mulVec,hp,column_lower,sub_zero] at hx
  have hs := supported ha V j.isLt (column_upper V j j.isLt (lt_add_one j.val))
  rw [screen_step,add_mulVec] at hs
  rw [forward,← mulVec_mulVec,hx,← mulVec_mulVec,layer,sub_mulVec,
    supported ha U hr hy,advance_eq ha _ hp]
  exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans hs).symm

end Portion

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
