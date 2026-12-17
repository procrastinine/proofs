import Kpz.YangianRange.ProbeBalance

/-!
# Simultaneous rotations of the two end corrections

Once the density is invariant, the variation of the open Hamiltonian
under a total spin is supported at the ends. A trace pairing at one
end recovers only that variation and an interior spin sees neither.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Endpoint

variable {k : ℕ} {U W X : Obs d k} {H : Obs d L} {A : Obs d (m+1)}
  {Y Z : One d}

variable (he : H - interval A L = padL d 0 L 0 k U + padL d 0 L (L-k) k W)
  (ha : SpinInvariant V A)

include he ha

lemma variation (hk : k ≤ L) (hy : Y ∈ lieImage V) :
    adM H (sumSpin Y L) = padL d 0 L 0 k (adM U (sumSpin Y k)) +
      padL d 0 L (L-k) k (adM W (sumSpin Y k)) := by
  rw [open_ad_spin he hk,show adM A (sumSpin Y (m+1)) = 0 from ad_eq_zero (spin_image ha hy).eq]
  simp [interval]

lemma middle (i : Fin L) (hl : k ≤ i.val) (hr : i.val+k < L)
    (hz : ntr Z = 0) (hy : Y ∈ lieImage V) : ntr (loc i Z * adM H (sumSpin Y L)) = 0 := by
  have hi : (siteMU i).ptr (loc i Z) = 0 := by
    rw [ntr,Fintype.card_fin] at hz
    rw [ptr_loc_self,hz,zero_smul]
  rw [variation he ha (by omega) hy,← ntr_ptr i,
    MU.ptr_mul_right _ (MU.comm_add _ (pad_before _ i (by omega)) (pad_after _ i (by omega))),
    hi,zero_mul,ntr_zero]

lemma left (hk : 2*k ≤ L) (hx : ntr X = 0) (hy : Y ∈ lieImage V) :
    ntr (padL d 0 L 0 k X * adM H (sumSpin Y L)) = ntr (X * adM U (sumSpin Y k)) := by
  rw [variation he ha (by omega) hy,Matrix.mul_add,ntr_add,← padL_mul (by omega),
    ntr_pad (by omega),ntr_separate ((pad_before X).weaken (by omega)) (pad_after _),
    ntr_pad (by omega),hx,zero_mul,add_zero]

lemma right (hk : 2*k ≤ L) (hx : ntr X = 0) (hy : Y ∈ lieImage V) :
    ntr (padL d 0 L (L-k) k X * adM H (sumSpin Y L)) = ntr (X * adM W (sumSpin Y k)) := by
  rw [variation he ha (by omega) hy,Matrix.mul_add,ntr_add,← padL_mul (by omega),
    ntr_pad (by omega),ntr_mul_comm (padL d 0 L (L-k) k X),
    ntr_separate ((pad_before _).weaken (by omega)) (pad_after X),
    ntr_pad (by omega) X,hx,mul_zero,zero_add]

lemma left_pair (hk : 2*k ≤ L) (hx : ntr X = 0) (hy : Y ∈ lieImage V)
    (i : Fin L) (hl : k ≤ i.val) (hr : i.val+k < L) (b : Fin N) :
    separatedPair V Y H (padL d 0 L 0 k X) (loc i (V.T b)) =
      (V.cT:ℂ) * ntr (X * adM U (sumSpin (adM (V.T b) Y) k)) := by
  simp only [separatedPair,left he ha hk hx (lieImage_ad (spin_mem V _) hy),
    middle he ha i hl hr (V.ntr_T b) (spin_mem V _),trace_loc_spin (V.ntr_T b),
    V.trace_orth,mul_ite,mul_zero,add_zero,sum_ite_eq,mem_univ,ite_true]
  exact mul_comm _ _

lemma right_pair (hk : 2*k ≤ L) (hx : ntr X = 0) (hy : Y ∈ lieImage V)
    (i : Fin L) (hl : k ≤ i.val) (hr : i.val+k < L) (b : Fin N) :
    separatedPair V Y H (loc i (V.T b)) (padL d 0 L (L-k) k X) =
      -(V.cT:ℂ) * ntr (X * adM W (sumSpin (adM (V.T b) Y) k)) := by
  have heq (a : Fin N) : ntr (V.T b * adM (V.T a) Y) =
      -ntr (adM (V.T b) Y * V.T a) := by
    rw [ntr_ad_swap,ad_skew Y,Matrix.mul_neg,← ntrL_apply,← ntrL_apply,map_neg,neg_neg]
  simp only [separatedPair,right he ha hk hx (spin_mem V _),
    middle he ha i hl hr (V.ntr_T b) (lieImage_ad (spin_mem V _) hy),
    trace_loc_spin (V.ntr_T b),zero_mul,zero_add,heq,neg_mul,Finset.sum_neg_distrib]
  congr 1
  have hh := spin_resolution (lieImage_ad (spin_mem V b) hy)
  apply_fun (fun T => ntr (X * adM W (Coproduct.spin d k T))) at hh
  simp only [map_sum,map_smul,Finset.mul_sum,mul_smul_comm,ntr_sum,ntr_smul,
    Coproduct.spin_apply] at hh
  exact hh

end Endpoint
end Kpz.Yangian.Range
