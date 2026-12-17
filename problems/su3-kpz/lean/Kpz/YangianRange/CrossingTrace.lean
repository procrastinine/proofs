import Kpz.YangianEnergy.Local
import Kpz.Yangian.Obstruction

/-!
# Cyclic cancellations in a shifted auxiliary trace

For two matrices on an auxiliary spin and a physical space, put a
test on the spin between them and trace that spin. The two twist
terms in the intertwining equations simplify after this operation.
Only the adjoint Casimir contributes an uncontracted insertion.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => auxHom (Fin d) ι
local notation "P" => siteHom (Fin d) ι
local notation "Jt" => PairM (Fin d) ι

def shift (G : LieAlg N) : ℂ := Complex.I / 2 * G.Cadj

lemma shift_ne (G : LieAlg N) : shift G ≠ 0 :=
  mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num))
    (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

def coeff (G : LieAlg N) (a b c : Fin N) : ℂ := (-1/2 : ℂ) * G.f a b c

lemma coeff_flip (G : LieAlg N) (a b c : Fin N) :
    coeff G a c b = -coeff G a b c := by
  rw [coeff,coeff,G.f_anti23,Complex.ofReal_neg,mul_neg]

lemma contraction (V : Rep G (Fin d)) (a : Fin N) :
    ∑ b, ∑ c, coeff G a b c • adM (V.T c) (V.T b) = shift G • V.T a := by
  have he (b : Fin N) :
      (∑ c, coeff G a b c • adM (V.T c) (V.T b)) =
        (Complex.I / 2) • adM (V.T b) (adM (V.T b) (V.T a)) := by
    rw [ad_apply (V.T b) (V.T a),V.comm]
    simp only [map_smul,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ad_skew (V.T c),smul_neg,← neg_smul,smul_smul,smul_smul,G.f_anti a b c,
      Complex.ofReal_neg,coeff]
    congr 1
    linear_combination (G.f a b c:ℂ) / 2 * Complex.I_mul_I
  simp_rw [he]
  have ht : ∑ b, adM (V.T b) (adM (V.T b) (V.T a)) = (G.Cadj : ℂ) • V.T a := V.cas_T a
  rw [← Finset.smul_sum,ht,smul_smul,shift]

def sandwich (M W : Jt) (X : One d) : Jt := M * A X * W

def channel (M W : Jt) : One d →ₗ[ℂ] Mat ι where
  toFun X := ptrAL (sandwich M W X)
  map_add' X Y := by simp only [sandwich,map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' z X := by
    simp only [sandwich,map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

lemma channel_apply (M W : Jt) (X : One d) :
    channel M W X = ptrAL (sandwich M W X) := rfl

lemma cyclic (X : One d) (S : Jt) : ptrAL (adM (A X) S) = 0 := by
  rw [ad_apply,map_sub,ptrAL_apply,ptrAL_apply,ptrA_aux_mul,sub_self]

lemma sand_action {M W : Jt} {T : One d} {Y : Mat ι}
    (hm : Commute M (A T + P Y)) (hw : Commute W (A T + P Y)) (X : One d) :
    adM (P Y) (sandwich M W X) =
      sandwich M W (adM T X) - adM (A T) (sandwich M W X) := by
  have hh : adM (A T + P Y) (A X) = A (adM T X) := by
    rw [ad_apply,ad_apply,add_mul,mul_add,aux_site_comm X Y,map_sub,map_mul,map_mul,
      add_sub_add_right_eq_sub]
  have h : adM (A T + P Y) (sandwich M W X) = sandwich M W (adM T X) := by
    rw [sandwich,ad_mul,ad_mul,ad_eq_zero hm.symm.eq,ad_eq_zero hw.symm.eq,hh,
      Matrix.zero_mul,zero_add,Matrix.mul_zero,add_zero,sandwich]
  rw [eq_sub_iff_add_eq,← h]
  simp only [ad_apply,add_mul,mul_add]
  abel

lemma pull {M W : Jt} {T : One d} {Y : Mat ι}
    (hm : Commute M (A T + P Y)) (hw : Commute W (A T + P Y))
    (U X : One d) :
    ptrAL (adM (A U * P Y) (sandwich M W X)) =
      ptrAL (A U * sandwich M W (adM T X)) -
      ptrAL (A (adM U T) * sandwich M W X) := by
  let S := sandwich M W X
  have he : ptrAL (adM (A U * P Y) S) = ptrAL (A U * adM (P Y) S) := by
    rw [ad_apply,ad_apply,Matrix.mul_sub,map_sub,map_sub,mul_assoc]
    refine congrArg (_ - ·) ?_
    rw [aux_site_comm U Y,← mul_assoc,ptrAL_apply,ptrAL_apply,ptrA_aux_mul]
  rw [he,sand_action hm hw,Matrix.mul_sub,map_sub,ad_apply (A T),ad_apply U T,
    map_sub A,map_mul A,map_mul A,Matrix.mul_sub,Matrix.sub_mul,map_sub,map_sub,
    mul_assoc,mul_assoc]
  refine congrArg (_ - ·) (congrArg (_ - ·) ?_)
  rw [ptrAL_apply,ptrAL_apply,ptrA_aux_mul T,mul_assoc]


lemma push {M W : Jt} {T : One d} {Y : Mat ι}
    (hw : Commute W (A T + P Y)) (U X : One d) :
    ptrAL (M * adM (A U * P Y) (A X) * W) =
      channel M W (adM U X) * Y - channel M W (adM U X * T) +
        ptrAL (A T * sandwich M W (adM U X)) := by
  have he : adM (A U * P Y) (A X) = A (adM U X) * P Y := by
    rw [ad_apply,ad_apply,map_sub,map_mul,map_mul,Matrix.sub_mul,
      mul_assoc,← aux_site_comm X Y,mul_assoc,mul_assoc]
  have hh : P Y * W = W * P Y - A T * W + W * A T := by
    have h := hw.eq
    rw [Matrix.mul_add,Matrix.add_mul] at h
    exact by linear_combination (norm := abel) -h
  rw [he,← mul_assoc,mul_assoc _ (P Y),hh,Matrix.mul_add,Matrix.mul_sub,map_add,map_sub,
    ← mul_assoc _ W,← mul_assoc _ (A T),← mul_assoc _ W,ptrAL_apply,ptrA_mul_siteHom,
    channel_apply,channel_apply,sandwich,sandwich,map_mul A,← mul_assoc M,
    ptrAL_apply,ptrAL_apply,ptrAL_apply,ptrAL_apply,ptrA_aux_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma antisymmetric (G : LieAlg N) (a : Fin N) (f : Fin N → Fin N → Mat ι) :
    (∑ b, ∑ c, coeff G a b c • f b c) +
    (∑ b, ∑ c, coeff G a b c • f c b) = 0 := by
  conv_lhs => rhs; rw [sum_comm]
  have h (b c : Fin N) : coeff G a c b • f b c = -(coeff G a b c • f b c) :=
    by rw [coeff_flip,neg_smul]
  simp_rw [h,Finset.sum_neg_distrib]
  exact add_neg_cancel _

def tilt (V : Rep G (Fin d)) (Y : Fin N → Mat ι) (a : Fin N) : Jt :=
  twist G (fun b => A (V.T b)) (fun b => P (Y b)) a

def part (V : Rep G (Fin d)) (Y : Fin N → Mat ι)
    (C : One d →ₗ[ℂ] Mat ι) (a : Fin N) (X : One d) : Mat ι :=
  ∑ b, ∑ c, coeff G a b c • (C (adM (V.T c) X) * Y b - C (adM (V.T c) X * V.T b))


lemma tilt_trace {M W : Jt} {Y : Fin N → Mat ι}
    (hm : ∀ a, Commute M (A (V.T a) + P (Y a)))
    (hw : ∀ a, Commute W (A (V.T a) + P (Y a))) (a : Fin N) (X : One d) :
    ptrAL (adM (tilt V Y a) (sandwich M W X)) +
      ptrAL (M * adM (tilt V Y a) (A X) * W) =
      part V Y (channel M W) a X -
        shift G • ptrAL (A (V.T a) * sandwich M W X) := by
  have h : shift G • ptrAL (A (V.T a) * sandwich M W X) =
      ∑ b, ∑ c, coeff G a b c • ptrAL (A (adM (V.T c) (V.T b)) * sandwich M W X) := by
    rw [← map_smul ptrAL,← smul_mul_assoc,← map_smul A,← contraction V]
    simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc]
  have hh := antisymmetric G a (fun b c => ptrAL (A (V.T c) *
    sandwich M W (adM (V.T b) X)))
  simp only [tilt,twist,ad_sum_left,ad_smul_left,map_sum,Finset.mul_sum,Finset.sum_mul,
    smul_mul_assoc,mul_smul_comm,map_smul,push (hw _),pull (hm _) (hw _)]
  rw [h]
  simp only [part,coeff,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hh ⊢
  exact by linear_combination (norm := abel) hh

end Kpz.Yangian.Range.Crossing
