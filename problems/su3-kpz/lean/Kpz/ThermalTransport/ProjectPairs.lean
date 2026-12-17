import Kpz.ThermalTransport.ProductTrace

/-!
# Simultaneous singleton projections in a quadratic expectation

Disjoint blocks containing just one site in the two operands may
be traced out independently. The combined number of projections
is exactly the gain in the two-colour counting formula.
-/

noncomputable section
open Matrix Finset Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian

namespace Kpz.ThermalTransport.Difference

variable {d n N : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {P X Y : Obs d n} {C E S T : Finset (Fin n)} {L : List (Finset (Fin n))}

theorem paired_projection (hd : L.Pairwise Disjoint) (hf : ∀ b ∈ L, Factor V P b)
    (hcore : ∀ b ∈ L, Disjoint C b → (S ∩ b).card + (T ∩ b).card = 1 → Disjoint E b)
    (hx : OnSites (E ∪ S) X) (hy : OnSites (E ∪ T) Y) :
    ∃ U ⊆ S, ∃ W ⊆ T, U.card + W.card = gains C S T L ∧
      (∀ i ∈ U ∪ W, ∃ b ∈ L, i ∈ b) ∧
      ntr (P * (Xᴴ * Y)) = ntr (P * ((traceSites U X)ᴴ * traceSites W Y)) := by
  induction L generalizing X Y with
  | nil =>
    exact ⟨∅,empty_subset _,∅,empty_subset _,by simp [gains],by simp,by simp [traceSites_empty]⟩
  | cons b L ih =>
    obtain ⟨hb,hd⟩ := List.pairwise_cons.mp hd
    have ih {X Y : Obs d n} := @ih X Y hd (fun c hc => hf c (List.mem_cons_of_mem _ hc))
      (fun c hc => hcore c (List.mem_cons_of_mem _ hc))
    simp only [gains,singleGain]
    by_cases hh : Disjoint C b ∧ (S ∩ b).card + (T ∩ b).card = 1
    · simp only [ite_eq_left hh]
      have he := hcore b List.mem_cons_self hh.1 hh.2
      have hs : (E ∪ S) ∩ b = S ∩ b := by
        rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp he,empty_union]
      have ht : (E ∪ T) ∩ b = T ∩ b := by
        rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp he,empty_union]
      have h := hh.2
      have hp := hf b List.mem_cons_self
      by_cases h₁ : (S ∩ b).card = 1
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₁
        obtain ⟨his,hib⟩ := mem_inter.mp (hi.symm ▸ mem_singleton_self i : i ∈ S ∩ b)
        have ht' : Disjoint (E ∪ T) b :=
          disjoint_iff_inter_eq_empty.mpr (ht.trans (card_eq_zero.mp (by omega)))
        obtain ⟨U,hu,W,hw,hc,hm,hx'⟩ := ih (preserve_support hx i) hy
        have hiu : i ∉ U := by
          intro h
          obtain ⟨c,hc',hi'⟩ := hm _ (mem_union_left _ h)
          exact disjoint_left.mp (hb c hc') hib hi'
        refine ⟨insert i U,insert_subset_iff.mpr ⟨his,hu⟩,W,hw,?_,?_,?_⟩
        · rw [card_insert_of_notMem hiu]; omega
        · intro j hj
          rw [insert_union,mem_insert] at hj
          rcases hj with rfl | hj
          · exact ⟨b,List.mem_cons_self,hib⟩
          obtain ⟨c,hc',hj'⟩ := hm j hj
          exact ⟨c,List.mem_cons_of_mem _ hc',hj'⟩
        · rw [traceSites_insert' hiu]
          exact (hp.project_left hx hy (hs.trans hi).subset ht' hib).trans hx'
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (T ∩ b).card = 1 by omega)
        obtain ⟨hit,hib⟩ := mem_inter.mp (hi.symm ▸ mem_singleton_self i : i ∈ T ∩ b)
        have hs' : Disjoint (E ∪ S) b :=
          disjoint_iff_inter_eq_empty.mpr (hs.trans (card_eq_zero.mp (by omega)))
        obtain ⟨U,hu,W,hw,hc,hm,hy'⟩ := ih hx (preserve_support hy i)
        have hiw : i ∉ W := by
          intro h
          obtain ⟨c,hc',hi'⟩ := hm _ (mem_union_right _ h)
          exact disjoint_left.mp (hb c hc') hib hi'
        refine ⟨U,hu,insert i W,insert_subset_iff.mpr ⟨hit,hw⟩,?_,?_,?_⟩
        · rw [card_insert_of_notMem hiw]; omega
        · intro j hj
          rw [union_insert,mem_insert] at hj
          rcases hj with rfl | hj
          · exact ⟨b,List.mem_cons_self,hib⟩
          obtain ⟨c,hc',hj'⟩ := hm j hj
          exact ⟨c,List.mem_cons_of_mem _ hc',hj'⟩
        · rw [traceSites_insert' hiw]
          exact (hp.project_right hx hy hs' (ht.trans hi).subset hib).trans hy'
    · simp only [ite_eq_right hh,zero_add]
      obtain ⟨U,hu,W,hw,hc,hm,he⟩ := ih hx hy
      refine ⟨U,hu,W,hw,hc,?_,he⟩
      intro j hj
      obtain ⟨c,hc',hj'⟩ := hm j hj
      exact ⟨c,List.mem_cons_of_mem _ hc',hj'⟩

end Kpz.ThermalTransport.Difference
