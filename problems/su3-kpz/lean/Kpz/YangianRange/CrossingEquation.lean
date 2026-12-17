import Kpz.YangianRange.CrossingTrace

/-!
# The equation for the crossed contraction

The two rapidities differ by half the adjoint Casimir times i.
This makes the only insertion outside the contracted map cancel.
At infinite rapidity the resulting equation says that the contraction
annihilates every commutator with a spin matrix.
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

def relation (V : Rep G (Fin d)) (Y : Fin N → Mat ι)
    (u : ℂ) (M : Jt) : Prop :=
  ∀ a, u • adM (A (V.T a)) M = M * tilt V Y a + tilt V Y a * M

lemma between {M W : Jt} {D : One d} {H : Jt} {u c : ℂ}
    (hm : u • adM (A D) M = M * H + H * M)
    (hw : (u+c) • adM (A D) W = -(W * H + H * W)) (X : One d) :
    u • channel M W (adM D X) + ptrAL (adM H (sandwich M W X)) +
      ptrAL (M * adM H (A X) * W) =
      c • (channel M W (X * D) - ptrAL (A D * sandwich M W X)) := by
  have h : u • adM (A D) W = -(W * H + H * W) - c • adM (A D) W :=
    eq_sub_of_add_eq (by rwa [← add_smul])
  have ha : A (adM D X) = adM (A D) (A X) := by rw [ad_apply,map_sub,map_mul,map_mul,ad_apply]
  have he : u • adM (A D) (sandwich M W X) =
      u • sandwich M W (adM D X) + adM H (sandwich M W X) +
      M * adM H (A X) * W -
      c • (sandwich M W (X * D) - sandwich M W X * A D) := by
    rw [sandwich,ad_mul,ad_mul,smul_add,← smul_mul_assoc,smul_add,
      ← smul_mul_assoc,hm,← mul_smul_comm,← mul_smul_comm,h,sandwich,ha]
    simp only [sandwich,ad_apply,map_mul A,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,smul_sub,smul_mul_assoc,mul_smul_comm,
      Matrix.mul_assoc]
    abel
  have hh := congrArg ptrAL he
  rw [map_smul,cyclic,smul_zero,map_sub,map_add,map_add,map_smul,map_smul,map_sub,
    ← channel_apply,← channel_apply,ptrAL_apply (sandwich M W X * A D),← ptrA_aux_mul] at hh
  exact sub_eq_zero.mp hh.symm

lemma recurrence {M W : Jt} {Y : Fin N → Mat ι} {u : ℂ}
    (hm : ∀ a, Commute M (A (V.T a) + P (Y a)))
    (hw : ∀ a, Commute W (A (V.T a) + P (Y a)))
    (hm' : relation V Y u M) (hw' : relation V Y (-(u + shift G)) W)
    (a : Fin N) (X : One d) :
    u • channel M W (adM (V.T a) X) =
      shift G • channel M W (X * V.T a) - part V Y (channel M W) a X := by
  have h := hw' a
  rw [neg_smul,neg_eq_iff_eq_neg] at h
  have he := between (hm' a) h X
  rw [add_assoc,tilt_trace hm hw,smul_sub,← add_sub_assoc,sub_left_inj] at he
  exact eq_sub_of_add_eq he

omit [DecidableEq ι] in
lemma part_trace (V : Rep G (Fin d)) (Y : Fin N → Mat ι)
    (C : One d →ₗ[ℂ] Mat ι) (hc : ∀ Z, C Z = ntr Z • C 1) (a : Fin N) (X : One d) :
    part V Y C a X = shift G • C (X * V.T a) := by
  have h (b c : Fin N) : C (adM (V.T c) X) * Y b - C (adM (V.T c) X * V.T b) =
      C (X * adM (V.T c) (V.T b)) := by
    rw [hc,hc (_ * _),hc (X * _),ntr_ad,neg_smul]
    rw [ad_apply,ntr_sub,ntr_mul_comm,sub_self,zero_smul,Matrix.zero_mul,zero_sub,neg_neg]
  rw [part,← map_smul C,← mul_smul_comm,← contraction V]
  simp only [h,Finset.mul_sum,map_sum,mul_smul_comm,map_smul]

end Kpz.Yangian.Range.Crossing
