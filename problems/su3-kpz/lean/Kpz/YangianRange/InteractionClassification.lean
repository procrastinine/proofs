import Kpz.YangianRange.FieldClassification
import Kpz.YangianRange.Original

/-!
# Classification for arbitrary finite-range interactions

A nonzero tested spin suffices. One first removes a uniquely
determined commuting uniform field. A nonzero bulk remainder
forces a rational square for the original Lie action and expands
uniquely in its hierarchy. For free restrictions these identities
hold exactly on every finite interval, without any end terms.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy Periodic

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v w : Fin N → ℝ}

theorem field_classification (hv : V.act v ≠ 0)
    (he : Ends (fun L => F L - interval A L)) (hh : Aᴴ = A) (hz : ntr A = 0) :
    PairTest V F v ↔
      ∃! w : Fin N → ℝ, Commute (V.act w) (V.act v) ∧
        (∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L)) ∧
        (Ends (fun L => F L - sumSpin (V.act w) L) ∨
          ∃ Q : RationalSquare V, ∃! c : Flows, c ≠ 0 ∧ width c ≤ m+1 ∧
            Ends (fun L => F L - sumSpin (V.act w) L - combination (Density Q) L c)) := by
  constructor
  · intro ht
    obtain ⟨w,B,hm,hb,ht',_,hr,hs⟩ := ht.remove_field hv he hh hz
    refine ⟨w,⟨hm,hr.invariant,?_⟩,fun _ h => unique_field hv h.2.1 hr.invariant⟩
    by_cases hend : Ends (fun L => F L - sumSpin (V.act w) L)
    · exact Or.inl hend
    obtain ⟨Q,c,hc,hu⟩ := (hr.nontrivial_iff hb ht' hv hend).mp hs
    refine Or.inr ⟨Q,c,⟨?_,hc⟩,fun _ h => hu _ h.2⟩
    intro h
    subst c
    exact hend (hc.2.congr (Eventually.of_forall fun _ => by rw [map_zero,sub_zero]))
  rintro ⟨w,⟨hm,hi,hend | ⟨Q,c,⟨_,_,hc⟩,_⟩⟩,_⟩
  · exact (pair_sub_field hm).mp (hend.ordered hi v).small
  exact (pair_sub_field hm).mp (hc.combination_test hi v)

namespace FreeInteraction

theorem classification (ha : FreeInteraction A F) (hv : V.act v ≠ 0) :
    PairTest V F v ↔
      ∃! w : Fin N → ℝ, Commute (V.act w) (V.act v) ∧
        ((∀ L, F L = sumSpin (V.act w) L) ∨
          ∃ Q : RationalSquare V, ∃! c : Flows, c ≠ 0 ∧ width c ≤ m+1 ∧
            ∀ L, F L = sumSpin (V.act w) L + freeFlow (Density Q) L c) := by
  have hs (w : Fin N → ℝ) (h : ∀ L, F L = sumSpin (V.act w) L) :
      ∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L) :=
    Eventually.of_forall fun L a => by rw [h L,sub_self]; exact Commute.zero_left _
  constructor
  · intro ht
    obtain ⟨w,⟨hm,hi,h⟩,_⟩ :=
      (field_classification hv ha.ends ha.herm ha.canonical.trace).mp ht
    refine ⟨w,⟨hm,?_⟩,?_⟩
    · rcases h with hend | ⟨Q,c,⟨hc,hc',he⟩,hu⟩
      · have hz : ntr (F 1 - sumSpin (V.act w) 1) = 0 := by
          rw [sumSpin,Fin.sum_univ_one,ntr_sub,ha.one,ntr_loc,V.ntr_act,sub_zero]
        have he := (ha.free.sub (Free.field (V.ntr_act w))).eq_zero hz hend
        exact Or.inl (fun L => sub_eq_zero.mp (congrFun he L))
      have hiff := fun c => ha.free.field_agreement (D:=Density Q) (c:=c) ha.one (V.ntr_act w)
      refine Or.inr ⟨Q,c,⟨hc,hc',(hiff c).mp he⟩,?_⟩
      exact fun g hg => hu g ⟨hg.1,hg.2.1,(hiff g).mpr hg.2.2⟩
    rintro w' ⟨_,h | ⟨Q,c,⟨_,_,hc⟩,_⟩⟩
    · exact unique_field hv (hs _ h) hi
    exact unique_field hv (Density.expansion_spin Q hc) hi
  rintro ⟨w,⟨hm,h | ⟨Q,c,⟨_,_,hc⟩,_⟩⟩,_⟩
  · have he : Ends (fun L => F L - sumSpin (V.act w) L) :=
      Ends.zero.congr (Eventually.of_forall fun L => by rw [h,sub_self])
    exact (pair_sub_field hm).mp (he.ordered (hs _ h) v).small
  exact Density.expansion_test Q hm hc

theorem complete (ha : FreeInteraction A F) (hv : V.act v ≠ 0) :
    (PairTest V F v ↔ Ends (fun L => adM (F L) (ordered V (V.act v) L))) ∧
    (PairTest V F v ↔
      ∃! w : Fin N → ℝ, Commute (V.act w) (V.act v) ∧
        ((∀ L, F L = sumSpin (V.act w) L) ∨
          ∃ Q : RationalSquare V, ∃! c : Flows, c ≠ 0 ∧ width c ≤ m+1 ∧
            ∀ L, F L = sumSpin (V.act w) L + freeFlow (Density Q) L c)) :=
  ⟨pair_iff_ends hv ha.ends ha.herm ha.canonical.trace,ha.classification hv⟩

end FreeInteraction
end Kpz.Yangian.Range
