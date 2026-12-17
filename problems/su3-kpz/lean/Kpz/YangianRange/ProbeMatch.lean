import Kpz.YangianRange.Bond
import Kpz.YangianRange.PeelBond
import Kpz.YangianRange.SliceCasimir

/-!
# A three-site equation with unlike left and right bonds

The two end probes yield a relation between two linear maps on the
Lie image. The diagonal Casimir of an alternating pair in the kernel
of the bracket excludes any nonzero solution.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalVertex

namespace Tensor

variable {b : ℂ} {h : Obs d 2} {X Y : Two d}

lemma read_left (X : Two d) (P : One d) :
    (siteMU (0:Fin 2)).ptr (toCfg X * loc 0 P) = loc 1 (slice X P) := by
  have he {s : ℕ} (j : Fin s) :
      (siteMU j.castSucc).ptr (place j X * loc j.castSucc P) =
        loc j.succ (slice X P) := by rw [← place_left,← place_mul,place_ptr_left]; rfl
  have hh := he (0 : Fin 1)
  rw [place_apply,padL_apply,Fin.val_zero,Nat.cast_zero,add_zero,toMat_emb] at hh
  exact hh

lemma read_right (Y : Two d) (P : One d) :
    (siteMU (1:Fin 2)).ptr (toCfg Y * loc 1 P) = loc 0 (slice (Yangian.flip Y) P) := by
  have he {s : ℕ} (j : Fin s) :
      (siteMU j.succ).ptr (place j Y * loc j.succ P) =
        loc j.castSucc (slice (Yangian.flip Y) P) := by
    rw [← place_right,← place_mul,place_ptr_right,trR_of_flip,map_mul,flip_kron]
    rfl
  have hh := he (0 : Fin 1)
  rw [place_apply,padL_apply,Fin.val_zero,Nat.cast_zero,add_zero,toMat_emb] at hh
  exact hh

lemma first_probe (hd : Detects V h b)
    (he : dLeft (toCfg X) 1 h = dLeft h 1 (toCfg Y)) (a : Fin N) :
    adM (loc (0:Fin 2) (slice X (V.T a))) h =
      b • adM (loc 0 (V.T a)) (toCfg Y) := by
  have hh := probe_left (b:=1) (by rw [one_smul]; exact read_left X (V.T a) :
    (siteMU (0:Fin 2)).ptr (toCfg X * loc 0 (V.T a)) = (1:ℂ) • loc 1 (slice X (V.T a))) h
  rw [he,hd.left.probe,one_smul] at hh
  unfold suffixPad at hh
  rw [← map_smul] at hh
  exact pad_injective (by omega : 1 + 2 ≤ 3) hh.symm

omit [NeZero d] in
lemma second_probe (P Q : One d) (Z : Obs d 2) :
    (siteMU (1:Fin 2)).ptr (adM (loc 0 P) Z * loc 1 Q) =
      adM (loc 0 P) ((siteMU (1:Fin 2)).ptr (Z * loc 1 Q)) := by
  rw [ad_skew,Matrix.neg_mul,MU.ptr_neg,read_ad (comm_loc_of_ne (by decide) P),
    ad_skew _ (loc 0 P),neg_neg]

lemma match_basis (hd : Detects V h b) (he : dLeft (toCfg X) 1 h = dLeft h 1 (toCfg Y))
    (a c : Fin N) : adM (V.T a) (slice X (V.T c)) =
      -adM (V.T c) (slice (Yangian.flip Y) (V.T a)) := by
  have hp := congrArg (fun Z => (siteMU (1:Fin 2)).ptr (Z * loc 1 (V.T a))) (first_probe hd he c)
  rw [second_probe,hd.right,map_smul,Matrix.smul_mul,MU.ptr_smul,second_probe,read_right] at hp
  have hi := smul_right_injective _ hd.ne hp
  rw [ad_skew,neg_inj]
  apply sub_eq_zero.mp
  apply loc_inj (0 : Fin 2)
  rw [loc_sub,ad_apply,ad_apply,loc_sub,loc_sub,← loc_mul_loc,← loc_mul_loc,← loc_mul_loc,
    ← loc_mul_loc]
  exact sub_eq_zero.mpr hi

lemma match_spin (hd : Detects V h b) (he : dLeft (toCfg X) 1 h = dLeft h 1 (toCfg Y))
    (A : One d) (ha : A ∈ lieImage V) (B : One d) (hb : B ∈ lieImage V) :
    adM A (slice X B) = -adM B (slice (Yangian.flip Y) A) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  simp only [Rep.lc_apply,ad_sum_left,ad_smul_left,map_sum,map_smul,Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by
    rw [match_basis hd he,smul_neg,smul_neg,smul_comm]

lemma cancel_right {Z : Obs d (m+1)} (hd : Detects V h b)
    (hr : (siteMU (Fin.last m)).ptr Z = 0) (he : dRight h m Z = 0) : Z = 0 := by
  have hx (a : Fin N) : adM (loc (Fin.last m) (V.T a)) Z = 0 := by
    have hb := hd.right.probe Z a
    rw [he,Matrix.zero_mul,MU.ptr_zero,eq_neg_iff_add_eq_zero,zero_add] at hb
    apply pad_injective (d:=d) (L:=m+2) (o:=0) (by omega)
    rw [map_zero]
    exact (smul_eq_zero.mp hb).resolve_left hd.ne
  exact (MU.ptr_of_comm _ (local_central hx)).symm.trans hr

theorem balanced_zero (r : Rigid V h) (hf : Full (toCfg X))
    (hz : Balanced (toCfg X) (highest h m))
    (hc : diagonalCas V X = ((2:ℂ)*G.Cadj) • X) : toCfg X = 0 := by
  obtain ⟨b,hd⟩ := r.detects
  obtain ⟨Z,hZ⟩ := r.three_sites hf hz
  obtain ⟨Y,rfl⟩ : ∃ Y : Two d, toCfg Y = Z := (reindexAlgEquiv ℂ ℂ (cfgEquiv d)).surjective Z
  have hm (i : Fin N) := slice_vanish hc _ (match_spin hd hZ) (spin_mem V i)
  have hy (i : Fin N) : adM (loc (0:Fin 2) (V.T i)) (toCfg Y) = 0 := by
    have hs := first_probe hd hZ i
    rw [hm,loc_zero,ad_apply,Matrix.zero_mul,Matrix.mul_zero,sub_zero] at hs
    exact (smul_eq_zero.mp hs.symm).resolve_left hd.ne
  have ho : occupied 0 (toCfg Y) = 0 := by
    rw [occupied_apply,MU.ptr_of_comm _ (local_central hy),sub_self]
  apply cancel_right hd hf.right
  rw [attachment_exchange,hZ,← dLeft_occupied,ho,map_zero]

end Tensor
end Kpz.Yangian.Range
