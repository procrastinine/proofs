import Kpz.YangianRange.FreeInvariant

/-!
# From finite sums on exact supports to one density

Take each term on the smallest interval containing its support.
The zero endpoint traces allow spectator sites in the interior.
Padding all terms on the right gives a common density. Its open
translation sum differs from the free restriction by exactly the
restriction to the last sites, one fewer than the common width.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

structure FreeInteraction (A : Obs d (m+1)) (F : ∀ L, Obs d L) : Prop where
  free : Free F
  one : ntr (F 1) = 0
  canonical : Canonical A
  herm : Aᴴ = A
  ends : Ends (fun L => F L - interval A L)

lemma interval_extend (hn : m ≤ n) (hL : n ≤ L) (A : Obs d (m+1)) :
    interval A L = interval (padL d 0 (n+1) 0 (m+1) A) L +
      padL d 0 L (L-n) n (interval A n) := by
  rw [interval,interval,interval,show L-m = (L-n)+(n-m) by omega,
    sum_range_add,map_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [pad_nested (by omega) (by omega),add_zero]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [pad_nested (by omega) (by omega)]

lemma interval_sum {ι : Type*} (s : Finset ι) (T : ι → Obs d (m+1)) (L : ℕ) :
    interval (∑ i ∈ s, T i) L = ∑ i ∈ s, interval (T i) L := by
  simp only [interval,map_sum]
  rw [sum_comm]

variable {ι : Type*} (s : Finset ι) (k : ι → ℕ) (Y : ∀ i, Obs d (k i+1))

theorem interval_join (hw : ∀ i ∈ s, k i ≤ n) (hL : n ≤ L) :
    (∑ i ∈ s, interval (Y i) L) =
      interval (∑ i ∈ s, padL d 0 (n+1) 0 (k i+1) (Y i)) L +
      padL d 0 L (L-n) n (∑ i ∈ s, interval (Y i) n) := by
  rw [interval_sum,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i hi => interval_extend (hw i hi) hL _

theorem free_terms (hw : ∀ i ∈ s, k i ≤ n) (hh : ∀ i ∈ s, (Y i)ᴴ = Y i)
    (hf : ∀ i ∈ s, Full (Y i)) :
    FreeInteraction (∑ i ∈ s, padL d 0 (n+1) 0 (k i+1) (Y i))
      (fun L => ∑ i ∈ s, interval (Y i) L) := by
  refine ⟨Free.sum s (fun i => interval (Y i)) (fun i hi => (hf i hi).free),?_,?_,?_,?_⟩
  · rw [ntr_sum]
    refine sum_eq_zero fun i hi => ?_
    rw [interval,ntr_sum]
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    rw [ntr_pad (by omega),(hf i hi).trace]
  · unfold Canonical
    rw [MU.ptr_sum]
    refine sum_eq_zero fun i hi => ?_
    have := hw i hi
    rw [ptr_pad (by omega) 0 _ rfl,(hf i hi).left,map_zero]
  · rw [conjTranspose_sum]
    exact sum_congr rfl fun i hi => by rw [← Kpz.Experiment.pad_adjoint,hh i hi]
  refine ⟨n,0,∑ i ∈ s, interval (Y i) n,?_⟩
  filter_upwards [eventually_ge_atTop n] with L hL
  rw [interval_join s k Y hw hL,add_sub_cancel_left,map_zero,zero_add]

end Kpz.Yangian.Range
