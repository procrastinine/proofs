import Kpz.YangianRange.MaximalClassification
import Kpz.YangianRange.TestDescent

/-!
# Classification for the originally specified symmetry

The ordered-pair criterion constructs the rational hierarchy of the
given simple Lie algebra as soon as the interaction is nonzero in the
bulk. The larger algebra is used only to obtain an auxiliary bond.
All conclusions are expressed in terms of the original representation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Periodic Kpz.ThermalHierarchy RootConstruction

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}

theorem Represents.local_bond (ha : Represents V A F) (hh : Aᴴ = A)
    (hz : ntr A = 0) (hv : V.act v ≠ 0) (ht : PairTest V F v) (hn : ¬ Ends F) :
    ∃ (h : Two d) (σ : ℝ), 0 < σ ∧ Invariant V h ∧ hᴴ = h ∧ Test V h σ (V.act v) := by
  have hy : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  obtain ⟨r,H,W,B,w,hg,he,_,hb₀,hB,hi,hm,hs⟩ := ha.maximal_test hh hz hv hy ht
  have hw : W.act w ≠ 0 := he.symm ▸ hv
  have hw₀ : w ≠ 0 := fun h => hw (by rw [h,W.act_zero])
  obtain ⟨Q⟩ := (Represents.self hi).rational hm hw hw₀ (hs w)
  have hb : PairTest V (interval B) v :=
    ((Represents.self hB.spin).test_local v).mpr ((hB.test_local v).mp ht)
  have hn' : ¬ Ends (interval B) := fun h =>
    hn ((hB.ends.add h).congr (Filter.Eventually.of_forall fun _ => sub_add_cancel _ _))
  refine ⟨Q.h8,2 * G.Cadj / H.Cadj,div_pos (mul_pos zero_lt_two G.Cadj_pos) H.Cadj_pos,
    spin_cfg.mp (restrict_spin hg (spin_cfg.mpr Q.invariant)),Q.herm,?_⟩
  exact Tensor.descend_test Q hg he hv hi hb₀ hn' hb (hs w)

theorem Represents.rational_of_nontrivial (ha : Represents V A F) (hh : Aᴴ = A)
    (hz : ntr A = 0) (hv : V.act v ≠ 0) (ht : PairTest V F v) (hn : ¬ Ends F) :
    Nonempty (RationalSquare V) := by
  obtain ⟨h,σ,hσ,hi,hh',ht'⟩ := ha.local_bond hh hz hv ht hn
  have hy : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  obtain ⟨i,_⟩ := Function.ne_iff.mp hy
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  have hV := Crossing.metric_ne hv
  exact (rational_iff_commuting (lt_of_le_of_ne (V.cT_nonneg i) (Ne.symm hV))).mpr
    (commuting_of_test ht' hi hh' hV hy hσ.ne')

/-- The original Lie algebra is sufficient for the entire classification,
even when the interaction has additional a priori symmetries. -/
theorem Represents.nontrivial_iff (ha : Represents V A F) (hh : Aᴴ = A)
    (hz : ntr A = 0) (hv : V.act v ≠ 0) (hn : ¬ Ends F) :
    PairTest V F v ↔ ∃ Q : RationalSquare V, ∃! c : Flows, width c ≤ m+1 ∧
      Ends (fun L => F L - combination (Density Q) L c) := by
  have hy : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  constructor
  · intro ht
    obtain ⟨Q⟩ := ha.rational_of_nontrivial hh hz hv ht hn
    exact ⟨Q,(Density.pair_iff Q hv ha hh hz hy).mp ht⟩
  rintro ⟨Q,hQ⟩
  exact (Density.pair_iff Q hv ha hh hz hy).mpr hQ

end Kpz.Yangian.Range
