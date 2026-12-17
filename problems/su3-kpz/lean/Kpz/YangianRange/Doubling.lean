import Kpz.YangianRange.Rotate
import Kpz.Yangian.RootIdentity

/-!
# Evaluating a two-site identity on two commuting actions

Take the direct sum of two matrix actions on the same space. Inside
the tensor square of this direct sum, keep the block for the first
action on the left and the second action on the right. Multiplication
of those two entries gives a representation when the retained
entries have disjoint support. This lets us apply the same root
identities to two intervals of different sizes.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [dpos : NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Coproduct

omit dpos

abbrev doubleDim (d L : ℕ) := Fintype.card (Cfg d L ⊕ Cfg d L)

abbrev index (d L : ℕ) : (Cfg d L ⊕ Cfg d L) ≃ Fin (doubleDim d L) :=
  Fintype.equivFin _

def pair (A B : Obs d L) : One (doubleDim d L) :=
  reindexAlgEquiv ℂ ℂ (index d L) (fromBlocks A 0 0 B)

lemma pair_add (A B C D : Obs d L) : pair A B + pair C D = pair (A+C) (B+D) := by
  rw [pair,pair,pair,← map_add,fromBlocks_add,add_zero]

lemma pair_neg (A B : Obs d L) : -pair A B = pair (-A) (-B) := by
  rw [pair,pair,← map_neg,fromBlocks_neg,neg_zero]

lemma pair_sub (A B C D : Obs d L) : pair A B - pair C D = pair (A-C) (B-D) := by
  rw [sub_eq_add_neg,pair_neg,pair_add,← sub_eq_add_neg,← sub_eq_add_neg]

lemma pair_mul (A B C D : Obs d L) : pair A B * pair C D = pair (A*C) (B*D) := by
  rw [pair,pair,pair,← map_mul,fromBlocks_multiply]
  simp

lemma pair_ad (A B C D : Obs d L) : adM (pair A B) (pair C D) = pair (adM A C) (adM B D) := by
  rw [ad_apply,ad_apply,ad_apply,pair_mul,pair_mul,pair_sub]

lemma pair_smul (z : ℂ) (A B : Obs d L) : z • pair A B = pair (z • A) (z • B) := by
  rw [pair,pair,← map_smul,fromBlocks_smul,smul_zero]

lemma pair_star (A B : Obs d L) : (pair A B)ᴴ = pair Aᴴ Bᴴ := by
  unfold pair
  rw [coe_reindexAlgEquiv,conjTranspose_reindex,
    fromBlocks_conjTranspose,conjTranspose_zero]

lemma pair_one : pair (1:Obs d L) 1 = 1 := by
  rw [pair,fromBlocks_one,map_one]

lemma pair_sum {ι : Type*} (s : Finset ι) (A B : ι → Obs d L) :
    ∑ i ∈ s, pair (A i) (B i) = pair (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | @insert i s hi ih => simp only [sum_insert hi,ih,pair_add]

def evaluate (d L : ℕ) : Two (doubleDim d L) →ₗ[ℂ] Obs d L where
  toFun X := Matrix.of fun i j => ∑ k : Cfg d L,
    X (index d L (.inl i), index d L (.inr k)) (index d L (.inl k), index d L (.inr j))
  map_add' X Y := by ext; simp [sum_add_distrib]
  map_smul' c X := by ext; simp [Finset.mul_sum]

lemma evaluate_pair (A B C D : Obs d L) :
    evaluate d L (pair A B ⊗ₖ pair C D) = A*D := by
  ext
  simp [evaluate,pair,reindex_apply,fromBlocks,Matrix.mul_apply]

inductive Restricts (m : ℕ) : Two (doubleDim d L) → Obs d L → Prop where
  | simple (A B C D : Obs d L) (ha : Before m A) (hd : After m D) :
      Restricts m (pair A B ⊗ₖ pair C D) (A*D)
  | zero : Restricts m 0 0
  | add {X Y : Two (doubleDim d L)} {A B : Obs d L} :
      Restricts m X A → Restricts m Y B → Restricts m (X+Y) (A+B)
  | scale (z : ℂ) {X : Two (doubleDim d L)} {A : Obs d L} :
      Restricts m X A → Restricts m (z • X) (z • A)

namespace Restricts

variable {X Y : Two (doubleDim d L)} {A B : Obs d L}

lemma out (hx : Restricts m X A) : evaluate d L X = A := by
  induction hx with
  | simple _ _ _ _ _ _ => exact evaluate_pair ..
  | zero => exact map_zero _
  | add _ _ ih jh => rw [map_add,ih,jh]
  | scale _ _ ih => rw [map_smul,ih]

lemma sub (hx : Restricts m X A) (hy : Restricts m Y B) :
    Restricts m (X-Y) (A-B) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact hx.add (by simpa only [neg_smul,one_smul] using hy.scale (-1))
lemma sum {ι : Type*} (s : Finset ι) (X : ι → Two (doubleDim d L)) (A : ι → Obs d L)
    (h : ∀ i ∈ s, Restricts m (X i) (A i)) :
    Restricts m (∑ i ∈ s, X i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma total_pair {A B : Obs d L} (ha : Before m A) (hb : After m B) :
    Restricts m (total (pair A B)) (A+B) := by
  have he := Restricts.simple A B 1 1 ha Avoid.one
  have hf := Restricts.simple 1 1 A B Avoid.one hb
  rw [pair_one,Matrix.mul_one] at he
  rw [pair_one,Matrix.one_mul] at hf
  exact he.add hf

include dpos

lemma mul_simple (A B C D : Obs d L) (ha : Before m A) (hd : After m D)
    {Y : Two (doubleDim d L)} {Z : Obs d L} (hy : Restricts m Y Z) :
    Restricts m ((pair A B ⊗ₖ pair C D) * Y) (A*D*Z) := by
  induction hy with
  | simple E F G H he hh =>
    rw [← mul_kronecker_mul,pair_mul,pair_mul,
      Matrix.mul_assoc A D,← Matrix.mul_assoc D,(commute_separate he hd).symm.eq,
      Matrix.mul_assoc E,← Matrix.mul_assoc]
    exact simple _ _ _ _ (ha.mul he) (hd.mul hh)
  | zero => rw [Matrix.mul_zero,Matrix.mul_zero]; exact zero
  | add _ _ ih jh => rw [Matrix.mul_add,Matrix.mul_add]; exact ih.add jh
  | scale z _ ih => rw [Matrix.mul_smul,Matrix.mul_smul]; exact ih.scale z

lemma mul (hx : Restricts m X A) (hy : Restricts m Y B) : Restricts m (X*Y) (A*B) := by
  induction hx with
  | simple C D E F hc hf => exact mul_simple _ _ _ _ hc hf hy
  | zero => rw [Matrix.zero_mul,Matrix.zero_mul]; exact zero
  | add _ _ ih jh => rw [Matrix.add_mul,Matrix.add_mul]; exact ih.add jh
  | scale z _ ih => rw [Matrix.smul_mul,Matrix.smul_mul]; exact ih.scale z

lemma ad (hx : Restricts m X A) (hy : Restricts m Y B) :
    Restricts m (adM X Y) (adM A B) :=
  (hx.mul hy).sub (hy.mul hx)

end Restricts
end Coproduct
end Kpz.Yangian.Range
