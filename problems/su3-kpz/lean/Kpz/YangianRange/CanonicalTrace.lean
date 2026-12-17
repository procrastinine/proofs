import Kpz.YangianRange.DistantPair

/-!
# Reading the spin variation of a single canonical density

An observable centered at the first site is orthogonal to every
translate centered at a different first site. Since simultaneous
rotations preserve this centering, the same probe isolates the
variation of a single density inside a finite interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A X : Obs d (m+1)} {Y : One d} {k : ℕ} {U W : Obs d k} {H : Obs d L}

lemma Canonical.trace (ha : Canonical A) : ntr A = 0 := by
  rw [← ntr_ptr (0:Fin (m+1)),show (siteMU (0:Fin (m+1))).ptr A = 0 from ha,ntr_zero]

lemma Canonical.spin (ha : Canonical A) (Y : One d) :
    Canonical (adM A (sumSpin Y (m+1))) := by
  unfold Canonical at *
  rw [ad_skew,MU.ptr_neg,← ThermalCurrent.Sparse.trace_generator,ha,map_zero,neg_zero]

lemma Canonical.loc_zero (h : ntr Y = 0) (m : ℕ) :
    Canonical (loc (0:Fin (m+1)) Y) := by
  rw [ntr,Fintype.card_fin] at h
  unfold Canonical
  rw [ptr_loc_self,h,zero_smul]

lemma Canonical.orthogonal (hx : Canonical X) (hi : o+m < L)
    (ha : (siteMU (⟨o,by omega⟩:Fin L)).Comm H) :
    ntr (padL d 0 L o (m+1) X * H) = 0 := by
  let i : Fin L := ⟨o,by omega⟩
  rw [← ntr_ptr i,MU.ptr_mul_right _ ha,ptr_pad (by omega) 0 _ rfl,
    show (siteMU (0:Fin (m+1))).ptr X = 0 from hx,map_zero,zero_mul,ntr_zero]

lemma Canonical.probe (hx : Canonical X) (ha : Canonical A) (hi : o+m < L) :
    ntr (padL d 0 L o (m+1) X * interval A L) = ntr (X * A) := by
  rw [interval,Finset.mul_sum,ntr_sum,sum_eq_single_of_mem o (mem_range.mpr (by omega)),
    ← padL_mul (by omega),ntr_pad (by omega)]
  intro j hj hj'
  have := mem_range.mp hj
  rcases lt_or_gt_of_ne hj' with h|h
  · rw [ntr_mul_comm]
    exact ha.orthogonal (by omega) (pad_after X _ h)
  exact hx.orthogonal hi (pad_after A _ h)

lemma Canonical.probe_spin (hx : Canonical X) (hi : o+m < L) (Y : One d) :
    ntr (padL d 0 L o (m+1) X * sumSpin Y L) = ntr (X * loc 0 Y) := by
  let i : Fin L := ⟨o,by omega⟩
  rw [sumSpin,Finset.mul_sum,ntr_sum,sum_eq_single_of_mem i (mem_univ _),
    ← padL_loc (show o+(m+1) ≤ L by omega) 0 (0:Fin (m+1)) i rfl Y,
    ← padL_mul (by omega),ntr_pad (by omega)]
  intro j _ hj
  exact hx.orthogonal hi (comm_loc_of_ne hj _)

lemma interval_ad_spin (A : Obs d (m+1)) (L : ℕ) (Y : One d) :
    adM (interval A L) (sumSpin Y L) = interval (adM A (sumSpin Y (m+1))) L := by
  rw [ad_skew,interval,interval,map_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [sumSpin_ad (by omega),ad_skew A,map_neg]

lemma padded_ad_spin (h : o+k ≤ L) (U : Obs d k) (Y : One d) :
    adM (padL d 0 L o k U) (sumSpin Y L) = padL d 0 L o k (adM U (sumSpin Y k)) := by
  rw [ad_skew,sumSpin_ad h,ad_skew U,map_neg]

lemma open_ad_spin (he : H - interval A L =
    padL d 0 L 0 k U + padL d 0 L (L-k) k W) (hk : k ≤ L) (Y : One d) :
    adM H (sumSpin Y L) = padL d 0 L 0 k (adM U (sumSpin Y k)) +
    padL d 0 L (L-k) k (adM W (sumSpin Y k)) + interval (adM A (sumSpin Y (m+1))) L := by
  have h (M N : Obs d L) : adM (M+N) (sumSpin Y L) =
      adM M (sumSpin Y L) + adM N (sumSpin Y L) := by
    rw [ad_apply,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add]; abel
  rw [sub_eq_iff_eq_add.mp he,h,h,padded_ad_spin (by omega),padded_ad_spin (by omega),
    interval_ad_spin]

lemma Canonical.probe_ad (hx : Canonical X) (ha : Canonical A)
    (he : H - interval A L = padL d 0 L 0 k U + padL d 0 L (L-k) k W)
    (hl : k ≤ o) (hr : o+k+m < L) (Y : One d) :
    ntr (padL d 0 L o (m+1) X * adM H (sumSpin Y L)) =
      ntr (X * adM A (sumSpin Y (m+1))) := by
  rw [open_ad_spin he (by omega),Matrix.mul_add,ntr_add,
    hx.orthogonal (by omega) (MU.comm_add _ (pad_before _ _ (by dsimp; omega))
      (pad_after _ _ (by dsimp; omega))),zero_add,hx.probe (ha.spin Y) (by omega)]

end Kpz.Yangian.Range
