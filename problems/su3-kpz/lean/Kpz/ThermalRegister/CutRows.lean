import Kpz.ThermalTransport.StackTrain
import Kpz.ThermalTransport.SweepBlock

/-!
# Two disjoint parts of a train

The split after k sites gives a left and a right unitary on the same
register. Sweeps on opposite halves using distinct registers commute.
Stacking two gates concatenates the two rows in written matrix order.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

def tailRow (R : Gate α d) (k : ℕ) : Joint α d n := R.Pk k (n-k)

lemma pk_list (R : Gate α d) (k l : ℕ) :
    R.Pk (r:=n) k l = R.Ul (lr n k l).reverse := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Gate.Pk,lr,ih]
    split_ifs with h
    · rw [List.reverse_append,List.reverse_singleton,List.singleton_append,Gate.Ul_cons]
    · rw [Matrix.one_mul]

lemma tail_unit (R : Gate α d) (k : ℕ) :
    (tailRow R k : Joint α d n)ᴴ * tailRow R k = 1 ∧
    (tailRow R k : Joint α d n) * (tailRow R k)ᴴ = 1 := by
  unfold tailRow
  rw [pk_list]
  exact R.Ul_unitary _

lemma tail_mul [NeZero d] [Nonempty α] (R : Gate α d) (hk : k ≤ n) :
    (tailRow R k : Joint α d n) * R.Uk k = R.Ug := by
  rw [tailRow,← R.Uk_add,Nat.add_sub_of_le hk,R.Uk_eq_Ug]

lemma stack_list (R : Gate α d) (S : Gate γ d) (L : List (Fin n)) (hL : L.Nodup) :
    (R.stack S).Ul L = eB2 α (S.Ul L) * eA2 γ (R.Ul L) := by
  unfold Gate.Ul
  have h := list_prod_mul_distrib (fun j => eB2 α (S.Rg j)) (fun j => eA2 γ (R.Rg j)) L
    hL (fun a _ a' _ haa => comm_eA2_eB2 haa _ _)
  rw [List.map_congr_left (fun j _ => Gate.stack_Rg R S j),h,map_list_prod (eB2 α),
    map_list_prod (eA2 γ),List.map_map,List.map_map]
  rfl

lemma head_stack [NeZero d] [Nonempty α] [Nonempty γ] (R : Gate α d) (S : Gate γ d) (k : ℕ) :
    (R.stack S).Uk (r:=n) k = eB2 α (S.Uk k) * eA2 γ (R.Uk k) := by
  simp only [Gate.Uk_eq_Ul,stack_list R S _ (lk_nodup _)]

lemma tail_stack (R : Gate α d) (S : Gate γ d) (k : ℕ) :
    (tailRow (R.stack S) k : Joint (α × γ) d n) = eB2 α (tailRow S k) * eA2 γ (tailRow R k) := by
  simp only [tailRow,pk_list,stack_list R S _ (List.nodup_reverse.mpr (lr_nodup _))]

lemma rows_commute (R : Gate α d) (S : Gate γ d) (L M : List (Fin n))
    (h : ∀ i ∈ L, ∀ j ∈ M, i ≠ j) :
    Commute (eA2 γ (R.Ul L)) (eB2 α (S.Ul M)) := by
  rw [Gate.Ul,Gate.Ul,map_list_prod,map_list_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact comm_eA2_eB2 (h i hi j hj) _ _

lemma tail_head [NeZero d] [Nonempty γ] (R : Gate α d) (S : Gate γ d) (k : ℕ) :
    Commute (eA2 γ (tailRow R k : Joint α d n)) (eB2 α (S.Uk k)) := by
  rw [tailRow,pk_list,Gate.Uk_eq_Ul]
  apply rows_commute
  intro i hi j hj he
  exact not_lt_of_ge (lr_mem _ i (List.mem_reverse.mp hi)).1 (he.symm ▸ lk_lt _ j hj)

end Auxiliary
end Kpz.ThermalTransport
