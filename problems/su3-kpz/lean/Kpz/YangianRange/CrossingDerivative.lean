import Kpz.YangianRange.CrossingTest

/-!
# The first coefficient seen by a shifted inverse row

If an error starts at order n in inverse rapidity, its scalar
part cancels at that order. Shifting the second rapidity by h
reveals n times h times the missing coefficient at the next order.
The matrix-valued derivative cancels by the inverse relation.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

lemma regular_weight (h : ℂ) : AnalyticAt ℂ (weight h) 0 := by
  have ha : AnalyticAt ℂ (fun z => 1+h*z) 0 :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)
  exact ha.fun_inv (by simp)

lemma regular_move (h : ℂ) : AnalyticAt ℂ (move h) 0 :=
  analyticAt_id.fun_mul (regular_weight h)

section Algebra

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] {M W Y : ℂ → E}

lemma after_move {Z : E} (h : ℂ) (hy : HasDerivAt Y Z 0) :
    HasDerivAt (fun z => Y (move h z)) Z 0 := by
  have hh : HasDerivAt Y Z (move h 0) := by rwa [move_zero]
  simpa only [Function.comp_def,one_smul] using hh.scomp 0 (move_deriv h)

lemma product_deriv (hm : AnalyticAt ℂ M 0) (hw : AnalyticAt ℂ W 0)
    (hu : ∀ᶠ z in 𝓝 (0:ℂ), M z * W z = 1) (h : ℂ) :
    HasDerivAt (fun z => M z * W (move h z)) 0 0 := by
  have hd := hm.differentiableAt.hasDerivAt
  have he := hw.differentiableAt.hasDerivAt
  have hz := (hd.fun_mul he).unique ((hasDerivAt_const (0:ℂ) (1:E)).congr_of_eventuallyEq hu)
  simpa only [move_zero,hz] using hd.fun_mul (after_move h he)

lemma shifted_deriv (hm : AnalyticAt ℂ M 0) (hw : AnalyticAt ℂ W 0) (hy : AnalyticAt ℂ Y 0)
    (hu : ∀ᶠ z in 𝓝 (0:ℂ), M z * W z = 1) (hm₀ : M 0 = 1) (hw₀ : W 0 = 1)
    (h : ℂ) (n : ℕ) :
    HasDerivAt (fun z => Y z * W (move h z) -
        weight h z^n • (M z * W (move h z) * Y (move h z) * W (move h z)))
      (((n:ℂ) * h) • Y 0) 0 := by
  have hd := hy.differentiableAt.hasDerivAt
  have he := after_move h hw.differentiableAt.hasDerivAt
  have hp := ((product_deriv hm hw hu h).fun_mul (after_move h hd)).fun_mul he
  have hh := (hd.fun_mul he).fun_sub (((weight_deriv h).pow n).fun_smul hp)
  simp only [move_zero,hm₀,hw₀,weight_zero,Pi.pow_apply,one_pow,one_mul,mul_one,zero_mul,
    zero_add,one_smul,mul_neg,neg_smul,← sub_eq_add_neg,sub_sub_cancel] at hh
  exact hh

end Algebra

omit [NeZero d] in
lemma deriv_partial {M : ℂ → register d m} {X : register d m} (hm : HasDerivAt M X 0) :
    HasDerivAt (fun z => ptrAL (M z)) (ptrAL X) 0 :=
  (ptrAL : register d m →ₗ[ℂ] Obs d m).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hm


def shifted (M W Y : ℂ → register d m) (h : ℂ) (n : ℕ) (z : ℂ) (U : One d) : Obs d m :=
  channel (Y z) (W (move h z)) U -
    weight h z^n • channel (M z) (W (move h z) * Y (move h z) * W (move h z)) U

variable {M W Y : ℂ → register d m}

omit [NeZero d] in
lemma shifted_regular (hm : AnalyticAt ℂ M 0) (hw : AnalyticAt ℂ W 0)
    (hy : AnalyticAt ℂ Y 0) (h : ℂ) (n : ℕ) (U : One d) :
    AnalyticAt ℂ (fun z => shifted M W Y h n z U) 0 := by
  have hb := hw.comp_of_eq (regular_move h) (move_zero h)
  have hs := hy.comp_of_eq (regular_move h) (move_zero h)
  exact (regular_channel hy hb U).fun_sub (((regular_weight h).fun_pow n).fun_smul
    (regular_channel hm ((hb.fun_mul hs).fun_mul hb) U))

omit [NeZero d] in
lemma shifted_zero (hm : M 0 = 1) (hw : W 0 = 1) (hy : Y 0 = phys (ptrA (Y 0)))
    (h : ℂ) (n : ℕ) (U : One d) : shifted M W Y h n 0 U = 0 := by
  rw [shifted,move_zero,weight_zero,one_pow,one_smul,hm,hw,Matrix.one_mul,Matrix.mul_one,
    channel_apply,channel_apply,sandwich,sandwich,Matrix.one_mul,Matrix.mul_one,hy,phys,
    aux_site_comm,sub_self]

omit [NeZero d] in
lemma shifted_at_one (hm : AnalyticAt ℂ M 0) (hw : AnalyticAt ℂ W 0) (hy : AnalyticAt ℂ Y 0)
    (hu : ∀ᶠ z in 𝓝 (0:ℂ), M z * W z = 1) (hm₀ : M 0 = 1) (hw₀ : W 0 = 1)
    (h : ℂ) (n : ℕ) :
    dslope (fun z => shifted M W Y h n z 1) 0 0 = ((n:ℂ) * h) • ptrA (Y 0) := by
  have hd := deriv_partial (shifted_deriv hm hw hy hu hm₀ hw₀ h n)
  rw [dslope_same,← ptrAL_apply,← map_smul]
  apply HasDerivAt.deriv
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  simp only [shifted,channel_apply,sandwich,map_one,Matrix.mul_one,map_sub,map_smul,mul_assoc]

omit [NeZero d] in
lemma shifted_factor (M W Y : ℂ → register d m) (h : ℂ) (n : ℕ) (z : ℂ) (U : One d) :
    changeTrace (M z) (W (move h z)) (z^n • Y z) (move h z^n • Y (move h z)) U =
      z^n • shifted M W Y h n z U := by
  simp only [change_apply,channel_apply,sandwich,shifted,smul_sub,move,mul_pow,
    Matrix.smul_mul,Matrix.mul_smul,map_smul,smul_smul]

end Kpz.Yangian.Range.Crossing
