import Kpz.YangianRange.EndpointInvariant

/-!
# Separating a commuting uniform field

One small ordered-pair derivative forces a finite-range Hermitian
interaction to be a sum of a uniform field and an invariant part.
The proof allows two arbitrary fixed end corrections. The invariant
part passes the same test and therefore passes it in every spin
direction.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v w : Fin N → ℝ}

lemma field_ends (m : ℕ) (Y : One d) : Ends (fun L =>
    sumSpin Y L - interval (loc (0:Fin (m+1)) Y) L) := by
  refine ⟨m,0,sumSpin Y m,?_⟩
  filter_upwards [eventually_ge_atTop m] with L hL
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hs : interval (loc (0:Fin (m+1)) Y) (n+m) = front n m (sumSpin Y n) := by
    rw [interval,Nat.add_sub_cancel,← Fin.sum_univ_eq_sum_range,sumSpin,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [front_loc]
    exact padL_loc (by omega) 0 _ _ rfl _
  rw [split_spin,hs,Nat.add_sub_cancel,map_zero,zero_add,add_sub_cancel_left]

lemma Ends.sub_field (he : Ends (fun L => F L - interval A L)) (Y : One d) :
    Ends (fun L => F L - sumSpin Y L - interval (A - loc 0 Y) L) := by
  apply (he.sub (field_ends m Y)).congr
  exact Eventually.of_forall fun L => by rw [interval_sub]; abel

omit [NeZero d] in
lemma ordered_sub_field (h : Commute (V.act w) (V.act v)) (H : Obs d L) :
    adM (H - sumSpin (V.act w) L) (ordered V (V.act v) L) =
      adM H (ordered V (V.act v) L) := by
  rw [Coproduct.ad_sub,← Coproduct.spin_apply,Coproduct.covariance (act_mem V w),ad_eq_zero h.eq]
  simp [ordered_eq_sites,loc_zero]

omit [NeZero d] in
lemma pair_sub_field (h : Commute (V.act w) (V.act v)) :
    PairTest V (fun L => F L - sumSpin (V.act w) L) v ↔ PairTest V F v := by
  simp only [PairTest,ordered_sub_field h]

theorem PairTest.remove_field (ht : PairTest V F v) (hv : V.act v ≠ 0)
    (he : Ends (fun L => F L - interval A L)) (hh : Aᴴ = A) (hz : ntr A = 0) :
    ∃ (w : Fin N → ℝ) (B : Obs d (m+1)),
      Commute (V.act w) (V.act v) ∧ Bᴴ = B ∧ ntr B = 0 ∧ Canonical B ∧
      Represents V B (fun L => F L - sumSpin (V.act w) L) ∧
      PairTest V (fun L => F L - sumSpin (V.act w) L) v := by
  obtain ⟨T,hT,_,hc,hE⟩ := he.canonical hh hz
  have hV := Crossing.metric_ne hv
  obtain ⟨w,hw⟩ := real_field hT hV
  have hb := ht.balance hE hc
  have hi := hb.subtract hV (act_mem V v) (V.act_herm v) hv (act_mem V w) hw
  have hm := hb.field_commutes hV (act_mem V v) (act_mem V w) hi
  have hs := (pair_sub_field hm).mpr ht
  have hB := hc.sub (Canonical.loc_zero (V.ntr_act w) m)
  refine ⟨w,_,hm,?_,hB.trace,hB,hs.represents hv hi (hE.sub_field _),hs⟩
  rw [conjTranspose_sub,hT,conjTranspose_loc,V.act_herm]

theorem pair_iff_ends (hv : V.act v ≠ 0)
    (he : Ends (fun L => F L - interval A L)) (hh : Aᴴ = A) (hz : ntr A = 0) :
    PairTest V F v ↔ Ends (fun L => adM (F L) (ordered V (V.act v) L)) := by
  refine ⟨fun ht => ?_,Ends.small⟩
  obtain ⟨w,B,hm,_,_,_,hr,hs⟩ := ht.remove_field hv he hh hz
  exact ((hr.test_ends v).mp hs).congr (Eventually.of_forall fun L => ordered_sub_field hm _)

end Kpz.Yangian.Range
