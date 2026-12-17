import Kpz.YangianRange.BulkTest

/-!
# A common width for invariant densities

An interaction may be specified by finitely many terms with different
widths, including terms with spectator sites in the middle. Padding on
the right yields a single density with the same bulk criterion.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Represents

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {ι : Type*}

lemma extend_to (ha : Represents V A F) (h : m ≤ n) :
    Represents V (padL d 0 (n+1) 0 (m+1) A) F := by
  induction n, h using Nat.le_induction with
  | base => rwa [padL_apply,Nat.cast_zero,add_zero,toMat_emb]
  | succ n h ih =>
    have hu := ih.extend
    rw [prefixPad,pad_nested (by omega) (by omega),zero_add] at hu
    exact hu

lemma zero : Represents V (0 : Obs d (m+1)) (fun _ => 0) :=
  ⟨fun _ => Commute.zero_left _,Eventually.of_forall fun _ _ => Commute.zero_left _,
    Ends.zero.congr (Eventually.of_forall fun L => by rw [interval_zero,sub_zero])⟩

lemma sum (s : Finset ι) (Y : ι → Obs d (m+1)) (X : ι → ∀ L, Obs d L)
    (h : ∀ i ∈ s, Represents V (Y i) (X i)) :
    Represents V (∑ i ∈ s, Y i) (fun L => ∑ i ∈ s, X i L) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem finite_interaction (s : Finset ι) (k : ι → ℕ) (Y : ∀ i, Obs d (k i+1))
    (h : ∀ i ∈ s, SpinInvariant V (Y i)) (hw : ∀ i ∈ s, k i ≤ n) :
    Represents V (∑ i ∈ s, padL d 0 (n+1) 0 (k i+1) (Y i))
      (fun L => ∑ i ∈ s, interval (Y i) L) :=
  sum s _ (fun i => interval (Y i)) (fun i hi => (self (h i hi)).extend_to (hw i hi))

end Represents

theorem finite_test {ι : Type*} (s : Finset ι) (k : ι → ℕ) (Y : ∀ i, Obs d (k i+1))
    (h : ∀ i ∈ s, SpinInvariant V (Y i)) (hw : ∀ i ∈ s, k i ≤ n) (y : Fin N → ℝ) :
    PairTest V (fun L => ∑ i ∈ s, interval (Y i) L) y ↔
      Difference (adM (∑ i ∈ s, padL d 0 (n+1) 0 (k i+1) (Y i))
        (ordered V (V.act y) (n+1))) :=
  (Represents.finite_interaction s k Y h hw).test_local y

end Kpz.Yangian.Range
