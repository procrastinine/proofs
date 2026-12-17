import Kpz.YangianRange.Interval
import Kpz.ThermalState.MarkInvariant

/-!
# The ordered spin acts locally on invariant matrices

Every pair joining an invariant subinterval to another interval
occurs in a product of their total spins. It therefore commutes
with the invariant matrix. This is the localization used for
finite interactions of arbitrary range.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d m}

lemma pad_ad (h : o + m ≤ L) (A B : Obs d m) :
    adM (padL d 0 L o m A) (padL d 0 L o m B) = padL d 0 L o m (adM A B) := by
  rw [ad_apply,ad_apply,map_sub,padL_mul h,padL_mul h]

lemma pad_commute (h : o + m ≤ L) {A B : Obs d m} (hc : Commute A B) :
    Commute (padL d 0 L o m A) (padL d 0 L o m B) := by
  rw [commute_iff_eq,← padL_mul h,← padL_mul h,hc.eq]

lemma sumSpin_ad (h : o + m ≤ L) (p : One d) (X : Obs d m) :
    adM (sumSpin p L) (padL d 0 L o m X) = padL d 0 L o m (adM (sumSpin p m) X) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hp : padL d 0 (o+m+k) o m X = front (o+m) k (back o m X) := by
    rw [front,back,pad_nested (by omega) le_rfl,zero_add]
  have hp' (Z : Obs d m) : padL d 0 (o+m+k) o m Z = front (o+m) k (back o m Z) := by
    rw [front,back,pad_nested (by omega) le_rfl,zero_add]
  rw [hp,hp',split_spin,ad_apply,Matrix.add_mul,Matrix.mul_add,
    (commute_parts _ _).eq]
  rw [← front_mul,← front_mul,split_spin,Matrix.add_mul,Matrix.mul_add,
    (commute_parts _ _).eq,← back_mul,← back_mul,ad_apply,map_sub,map_sub,map_add,map_add]
  abel

lemma pad_invariant (h : o + m ≤ L) (ha : SpinInvariant V A) :
    SpinInvariant V (padL d 0 L o m A) := by
  intro a
  apply Commute.symm
  rw [commute_iff_eq,← sub_eq_zero,← ad_apply,sumSpin_ad h,ad_eq_zero (ha a).symm.eq,map_zero]

omit [NeZero d] in
lemma invariant_act (ha : SpinInvariant V A) (v : Fin N → ℝ) :
    Commute A (sumSpin (V.act v) m) := by
  unfold sumSpin Rep.act
  simp only [loc_sum,loc_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  exact Commute.sum_right _ _ _ fun a _ => (ha a).smul_right _

omit [NeZero d] in
lemma invariant_ad (ha : SpinInvariant V A) (v : Fin N → ℝ) (a : Fin N) :
    Commute A (sumSpin (adM (V.T a) (V.act v)) m) := by
  rw [ad_apply,V.comm_act]
  simp only [sumSpin,loc_smul,← Finset.smul_sum]
  exact (invariant_act ha _).smul_right _

private lemma front_ordered (ha : SpinInvariant V A) (v : Fin N → ℝ) (n : ℕ) :
    adM (front m n A) (ordered V (V.act v) (m+n)) =
      front m n (adM A (ordered V (V.act v) m)) := by
  have ht (a : Fin N) : adM (front m n A)
      (tensor (sumSpin (adM (V.T a) (V.act v)) m) (sumSpin (V.T a) n)) = 0 :=
    ad_eq_zero ((pad_commute (by omega : 0+m ≤ m+n) (invariant_ad ha v a)).mul_right
      (commute_parts _ _)).eq
  rw [split_ordered,map_add,map_add,ad_eq_zero (commute_parts _ _).eq,add_zero,
    map_smul,map_sum,sum_eq_zero (fun a _ => ht a),smul_zero,add_zero]
  exact pad_ad (by omega) _ _

private lemma back_ordered (ha : SpinInvariant V A) (v : Fin N → ℝ) (n : ℕ) :
    adM (back n m A) (ordered V (V.act v) (n+m)) =
      back n m (adM A (ordered V (V.act v) m)) := by
  have ht (a : Fin N) : adM (back n m A)
      (tensor (sumSpin (adM (V.T a) (V.act v)) n) (sumSpin (V.T a) m)) = 0 :=
    ad_eq_zero ((commute_parts _ _).symm.mul_right (pad_commute le_rfl (ha a))).eq
  rw [split_ordered,map_add,map_add,ad_eq_zero (commute_parts _ _).symm.eq,zero_add,
    map_smul,map_sum,sum_eq_zero (fun a _ => ht a),smul_zero,add_zero]
  exact pad_ad le_rfl _ _

theorem ordered_pad (h : o+m ≤ L) (ha : SpinInvariant V A) (v : Fin N → ℝ) :
    adM (padL d 0 L o m A) (ordered V (V.act v) L) =
      padL d 0 L o m (adM A (ordered V (V.act v) m)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hp (Z : Obs d m) : padL d 0 (o+m+k) o m Z = front (o+m) k (back o m Z) := by
    rw [front,back,pad_nested (by omega) le_rfl,zero_add]
  rw [hp,front_ordered (pad_invariant le_rfl ha),back_ordered ha,hp]

theorem ordered_interval (A : Obs d (m+1)) (ha : SpinInvariant V A) (v : Fin N → ℝ) (L : ℕ) :
    adM (interval A L) (ordered V (V.act v) L) =
      interval (adM A (ordered V (V.act v) (m+1))) L := by
  rw [interval,interval,ad_apply,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => ordered_pad (by have := mem_range.mp hi; omega) ha v

end Kpz.Yangian.Range
