import Kpz.Ballistic.JointSize
import Kpz.ThermalDefect.Last

/-!
# Sums of insertions along a unitary pass

A register visits the sites in increasing order. Before each visit we
record a joint observable of the register and the new spin. Its value
at the input is the conjugate by the preceding gates.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect
variable (R : Gate α d) (X : Term α d)

omit [Nonempty α] in
lemma pad_term {o : ℕ} (h : o + m ≤ n) (i : Fin m) (j : Fin n)
    (hj : j.val = o+i.val) : pad n o (thA i X) = thA j X := by
  have he {l : ℕ} (i : Fin l) (a b : α) : block a b (thA i X) = loc i (block a b X) := rfl
  refine ext_blocks fun a b => ?_
  rw [block_pad,he,he,padL_loc h 0 i j hj]

def visit (i : Fin n) : Joint α d n := (R.Uk i.val)ᴴ * thA i X * R.Uk i.val

def passSum (n : ℕ) : Joint α d n := ∑ i : Fin n, visit R X i

lemma visit_pad (h : m ≤ n) (i : Fin m) (j : Fin n) (hj : j.val = i.val) :
    pad n 0 (visit R X i) = visit R X j := by
  have e := R.Uk_add (r := n) 0 i.val
  rw [zero_add,Gate.Uk,Matrix.mul_one] at e
  have hp : 0+m ≤ n := by omega
  rw [visit,visit,pad_mul _ _ hp,pad_mul _ _ hp,pad_star,pad_partial R hp i.isLt.le,
    pad_term X hp i j (by omega),← e,hj]

lemma visit_extend {o : ℕ} (h : o+m ≤ n) (i : Fin m) (j : Fin n)
    (hj : j.val = o+i.val) : extendLeft R n o (visit R X i) = visit R X j := by
  rw [visit,visit,extendLeft_eq,pad_mul _ _ h,pad_mul _ _ h,pad_star,pad_partial R h i.isLt.le,
    pad_term X h i j hj,hj,R.Uk_add,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma pass_additive : Additive R (passSum R X) := by
  refine ⟨by simp [passSum],fun n m => ?_⟩
  rw [passSum,Fin.sum_univ_add,passSum,passSum,map_sum,map_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => (visit_pad R X (by omega) i (i.castAdd m) rfl).symm)
    (sum_congr rfl fun i _ => (visit_extend R X le_rfl i (i.natAdd n) rfl).symm)

omit [Nonempty α] [NeZero d] in
lemma sum_herm (hx : Xᴴ = X) (n : ℕ) : (passSum R X n)ᴴ = passSum R X n := by
  simp only [passSum,conjTranspose_sum,visit,conjTranspose_mul,conjTranspose_conjTranspose,
    ← thA_conjTranspose,hx,Matrix.mul_assoc]


def record (Y : Matrix α α ℂ) (n k : ℕ) : Joint α d n :=
  (R.Uk k)ᴴ * auxHom α _ Y * R.Uk k

lemma prefix_record (Y : Matrix α α ℂ) (h : m ≤ n) :
    (∑ k ∈ range m, record R Y n k) = pad n 0 (passSum R (auxHom α _ Y) m) := by
  rw [← Fin.sum_univ_eq_sum_range,passSum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [visit_pad R _ h i ⟨i.val,by omega⟩ rfl,visit,thA_aux]
  rfl

lemma pass_partial (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then visit R X i else 0) = pad n 0 (passSum R X k) := by
  rw [← sum_filter,passSum,map_sum]
  refine (sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin n)) ?_ ?_ ?_ ?_).symm
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg (Fin.val (n:=n)) hij)
  · intro j hj
    exact ⟨⟨j.val,(mem_filter.mp hj).2⟩,mem_univ _,rfl⟩
  · exact fun i _ => visit_pad R X hk i _ rfl

end Kpz.Ballistic
