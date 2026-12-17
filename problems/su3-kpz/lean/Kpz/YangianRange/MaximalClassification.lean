import Kpz.YangianRange.MaximalTest
import Kpz.YangianRange.Maximal
import Kpz.YangianRange.RationalClassification
import Kpz.Yangian.CartanSquare

/-!
# The rational hierarchy from an ordered-pair test

For the full algebra of on-site symmetries, the test itself constructs
the gate. If only a subalgebra is specified, one can first pass to the
full algebra without increasing the range. Endpoint changes of the
density do not affect the coefficients of the resulting hierarchy.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Setting

namespace Kpz.Yangian.Range

open Periodic Block RootConstruction

variable {N d m : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {v y : Fin N → ℝ} {F F' H : ∀ L, Obs d L}

theorem Represents.rational (ha : Represents V A F) (hm : Maximal V A)
    (hv : V.act v ≠ 0) (hy : y ≠ 0) (ht : PairTest V F y) :
    Nonempty (RationalSquare V) := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp hy
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  have hV := Crossing.metric_ne hv
  apply (rational_iff_commuting (lt_of_le_of_ne (V.cT_nonneg i) (Ne.symm hV))).mpr
  exact fun R => ha.commuting_root_operators hm R hV hy ht

theorem Represents.maximal_iff (ha : Represents V A F) (hm : Maximal V A)
    (hv : V.act v ≠ 0) (hh : Aᴴ = A) (hz : ntr A = 0) (hy : y ≠ 0) :
    PairTest V F y ↔
      ∃ Q : RationalSquare V, ∃! c : Flows, width c ≤ m+1 ∧
        Ends (fun L => F L - combination (Density Q) L c) := by
  constructor
  · intro ht
    obtain ⟨Q⟩ := ha.rational hm hv hy ht
    exact ⟨Q,(Density.pair_iff Q hv ha hh hz hy).mp ht⟩
  rintro ⟨Q,h⟩
  exact (Density.pair_iff Q hv ha hh hz hy).mpr h

lemma Ends.change (he : Ends (fun L => F L - F' L)) :
    Ends (fun L => F L - H L) ↔ Ends (fun L => F' L - H L) := by
  constructor
  · intro h
    exact (h.sub he).congr (Eventually.of_forall fun _ => by abel)
  intro h
  exact (he.add h).congr (Eventually.of_forall fun _ => by abel)

theorem Represents.maximal_hierarchy (ha : Represents V A F) (hh : Aᴴ = A)
    (hz : ntr A = 0) (hv : V.act v ≠ 0) (hy : y ≠ 0) (ht : PairTest V F y) :
    ∃ (r : ℕ) (G' : LieAlg r) (W : Rep G' (Fin d)) (B : Obs d (m+1)) (w : Fin r → ℝ),
      lieImage V ≤ lieImage W ∧ W.act w = V.act v ∧ Bᴴ = B ∧ ntr B = 0 ∧
      Represents V B F ∧ SpinInvariant W B ∧ Maximal W B ∧
      Nonempty (RationalSquare W) ∧ ∀ Q' : RationalSquare W, ∃! c : Flows, width c ≤ m+1 ∧
        Ends (fun L => F L - combination (Density Q') L c) := by
  obtain ⟨r,G',W,B,w,hg,he,hb,hb₀,hB,hi,hm,ht'⟩ := ha.maximal_test hh hz hv hy ht
  have hw : W.act w ≠ 0 := he.symm ▸ hv
  have hw₀ : w ≠ 0 := by
    intro h
    exact hw (h.symm ▸ W.act_zero)
  have hW := Represents.self hi
  obtain ⟨Q⟩ := hW.rational hm hw hw₀ (ht' w)
  refine ⟨r,G',W,B,w,hg,he,hb,hb₀,hB,hi,hm,⟨Q⟩,fun Q' => ?_⟩
  simpa only [Ends.change hB.ends] using (Density.pair_iff Q' hw hW hb hb₀ hw₀).mp (ht' w)

end Kpz.Yangian.Range
