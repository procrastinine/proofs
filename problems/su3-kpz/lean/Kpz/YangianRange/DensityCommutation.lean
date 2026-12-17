import Kpz.YangianRange.Density

/-!
# Bulk commutation of open sums in a regular hierarchy

A wrapping density can only see the two end regions. Thus a test
two interaction ranges from the ends sees exactly the same nested
commutator as on a periodic chain.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range

open Periodic Cells

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d]

namespace Density

open Row

lemma wrap [NeZero L] (hn : n+2 ≤ L) (i : Fin L) (hi : L < i.val+(n+2))
    {X : Obs d L} (hx : Row.Interior (n+1) X) : Commute (Q.densityAt n i) X := by
  refine (Q.local_densityAt i n X ?_).symm
  intro j hj A
  obtain ⟨t, rfl⟩ := mem_segment.mp hj
  have ht := t.isLt
  have he : (t.val : Fin L).val = t.val := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  by_cases h : i.val + t.val < L
  · exact commute_separate hx.2 ((loc_after _ A).weaken (by
      rw [Fin.val_add, he, Nat.mod_eq_of_lt h]; omega))
  · exact (commute_separate ((loc_before _ A).weaken (by
      rw [Fin.val_add, he, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega)) hx.1).symm

lemma interior_interval [NeZero L] (hn : n+2 ≤ L)
    {X : Obs d L} (hx : Row.Interior (n+1) X) :
    adM (interval (Density Q n) L) X = adM (Q.chargeAt L n) X := by
  let f := fun i : ℕ => adM (Q.densityAt n (i:Fin L)) X
  have he : ∑ i ∈ range (L-(n+1)), f i = ∑ i ∈ range L, f i := by
    refine Finset.sum_subset (range_mono (by omega)) ?_
    intro i hi hi'
    rw [mem_range] at hi
    rw [mem_range] at hi'
    exact ad_eq_zero (wrap Q hn (i:Fin L)
      (by rw [Fin.val_natCast, Nat.mod_eq_of_lt hi]; omega) hx).eq
  rw [interval, RationalSquare.chargeAt, ad_apply, ad_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (he.trans ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hl := mem_range.mp hi
    have hp : (i:Fin L).val = i := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have ha := at_site Q n (i:Fin L) (by omega)
    rw [hp] at ha
    rw [ha]
    rfl
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [f, Fin.cast_val_eq_self, ad_apply]

theorem pair_commutes (n m : ℕ) :
    InteriorCommutes (interval (Density Q n)) (interval (Density Q m)) := by
  refine ⟨n+1+(m+1), ?_⟩
  filter_upwards [eventually_ge_atTop (n+m+2)] with L hL
  have : NeZero L := ⟨by omega⟩
  intro i hi hi' X
  have hn : n+2 ≤ L := by omega
  have hm : m+2 ≤ L := by omega
  have hp := Interior.local_spin i hi hi' X
  have hq := hp.weaken (show m+1+(n+1) ≤ n+1+(m+1) by omega)
  apply sub_eq_zero.mp
  change adM _ (loc i X) = 0
  rw [jacobi, interior_interval Q hn (hp.grow (Density Q m)),
    interior_interval Q hm (hq.grow (Density Q n)),
    interior_interval Q hn (hp.weaken (by omega)), interior_interval Q hm (hq.weaken (by omega)),
    ad_comm (Q.hierarchy_commute hn hm).eq, sub_self]

theorem interior_commutes (n : ℕ) :
    InteriorCommutes (interval (Density Q n)) (interval (toCfg Q.h8)) := by
  rw [← zero Q]
  exact pair_commutes Q n 0

end Density
end Kpz.Yangian.Range
