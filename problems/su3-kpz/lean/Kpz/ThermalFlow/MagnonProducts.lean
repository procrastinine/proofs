import Kpz.ThermalFlow.MagnonMode
import Kpz.YangianEnergy.Saw
import Kpz.YangianEnergy.Hamiltonian

/-!
# Localized spin flips on a ring

Matrices whose columns lie on the product of the polarized lines
represent the vacuum. Applying a lowering on the left gives a flipped
state with the same right support. These operators on distinct sites
are linearly independent.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {N d L n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {p F : One d} {κ : ℝ} {h : Two d}


def polarized (p : One d) (L : ℕ) : ChainOp d L := tp p

def flipped (p F : One d) (i : Fin L) : ChainOp d L := loc i F * polarized p L

lemma holds (hp : p * p = p) (i : Fin L) :
    loc i p * polarized p L = polarized p L := by
  rw [polarized,tp,loc_mul_tpv,hp,Function.update_eq_self]

lemma holds_all {M : ChainOp d L} (hm : ∀ i : Fin L, loc i p * M = M) :
    polarized p L * M = M := by
  let gs : Fin L → One d := fun _ => p
  have he (k : ℕ) (hk : k ≤ L) : tpv (rk k gs) * M = M := by
    induction k with
    | zero => rw [tpv_rk_zero,Matrix.one_mul]
    | succ k ih =>
      rw [tpv_rk_succ _ hk,Matrix.mul_assoc,ih (by omega)]
      exact hm _
  simpa only [rk_self,polarized,tp,gs] using he L le_rfl

lemma polarized_herm (hp : pᴴ = p) : (polarized p L)ᴴ = polarized p L := by
  simp only [polarized,tp,tpv_conjTranspose,hp]

lemma stable {M : ChainOp d L} (hp : pᴴ = p) (hm : Mᴴ = M)
    (he : polarized p L * (M * polarized p L) = M * polarized p L) :
    Commute M (polarized p L) := by
  have ht := congrArg conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul,polarized_herm hp,hm,Matrix.mul_assoc] at ht
  exact he.symm.trans ht

lemma stable_of_local {M : ChainOp d L} (hp : pᴴ = p) (hi : p*p=p) (hm : Mᴴ = M)
    (he : ∀ i : Fin L, adM M (loc i p) * polarized p L = 0) :
    Commute M (polarized p L) := by
  apply stable hp hm
  apply holds_all
  intro i
  have h := he i
  rw [ad_apply,Matrix.sub_mul,Matrix.mul_assoc,holds hi,Matrix.mul_assoc,sub_eq_zero] at h
  exact h.symm

private lemma tpv_nonzero {g : Fin L → One d} (hg : ∀ i, g i ≠ 0) : tpv g ≠ 0 := by
  have hn (i : Fin L) : ∃ a b, g i a b ≠ 0 := by
    by_contra! h
    exact hg i (Matrix.ext fun a b => h a b)
  choose f u hu using hn
  intro h
  have e := congrFun (congrFun h f) u
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hu i)) e

variable (H : Hopping h p F κ)
include H

lemma Hopping.flipped_ne (i : Fin L) : flipped p F i ≠ 0 := by
  rw [flipped,polarized,tp,loc_mul_tpv]
  apply tpv_nonzero
  intro j
  by_cases h : j = i
  · rw [h,Function.update_self]
    exact H.lowers
  rw [Function.update_of_ne h]
  exact H.site

lemma Hopping.project (i j : Fin L) :
    loc i p * flipped p F j = if i = j then 0 else flipped p F j := by
  rw [flipped,← Matrix.mul_assoc]
  by_cases hij : i = j
  · rw [ite_eq_left hij,hij,loc_mul_loc,H.orthogonal,loc_zero,Matrix.zero_mul]
  rw [ite_eq_right hij,loc_comm hij p F,Matrix.mul_assoc,holds H.idem]

theorem Hopping.independent (f : Fin L → ℂ) (hz : ∑ i, f i • flipped p F i = 0)
    (i : Fin L) : f i = 0 := by
  have h : (1 - loc i p) * (∑ j, f j • flipped p F j) = 0 := by rw [hz,Matrix.mul_zero]
  rw [Finset.mul_sum,sum_eq_single i] at h
  · rw [Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,H.project,ite_eq_left rfl,sub_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (H.flipped_ne i)
  · intro j _ hj
    rw [Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,H.project,ite_eq_right hj.symm,
      sub_self,smul_zero]
  · simp

end Kpz.Yangian.Magnon
