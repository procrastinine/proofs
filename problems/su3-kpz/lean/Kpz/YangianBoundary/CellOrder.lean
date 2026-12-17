import Kpz.YangianEnergy.CellSpin
import Kpz.Yangian.OpenChain

/-!
# Ordered spin pairs after blocking

The spin pairs inside a single cell survive blocking. For spins in
different cells the ordered sum uses only the two total spin actions.
The formula below includes both terms.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

variable {N d m L : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) (q : One d)

def insideOrder (m : ℕ) : One (d^m) :=
  reindex finFunctionFinEquiv finFunctionFinEquiv (ordered V q m)

def acrossOrder (m L : ℕ) : Obs (d^m) L :=
  -Complex.I • ∑ a, ∑ j : Fin L,
    (∑ i ∈ Iio j, loc i (cellSpin (adM (V.T a) q) m)) * loc j (cellSpin (V.T a) m)

lemma index_lt_pair (i j : Fin L) (a b : Fin m) :
    index m L (i,a) < index m L (j,b) ↔ i < j ∨ (i = j ∧ a < b) := by
  rw [Fin.lt_def,index_val,index_val]
  have h₁ (i j : Fin L) (h : i < j) : m*i.val + m ≤ m*j.val :=
    (Nat.mul_succ m i.val).symm.le.trans (Nat.mul_le_mul_left m (show i.val+1 ≤ j.val from h))
  rcases lt_trichotomy i j with h|rfl|h
  · exact iff_of_true (by have := h₁ i j h; omega) (Or.inl h)
  · simp only [lt_self_iff_false,false_or,true_and,Fin.lt_def]
    omega
  · have := h₁ j i h
    omega

def earlier (a : Fin m) (A : One d) := ∑ b ∈ Iio a, inside b A

lemma cellMap_earlier (j : Fin L) (b : Fin m) (A : One d) :
    cellMap d m L (∑ x ∈ Iio (index m L (j,b)), loc x A) =
      (∑ i ∈ Iio j, loc i (cellSpin A m)) + loc j (earlier b A) := by
  have e : Iio (index m L (j,b)) = univ.filter (· < index m L (j,b)) := by ext; simp
  rw [e,Finset.sum_filter,← Equiv.sum_comp (index m L)
    (fun i => if i < index m L (j,b) then loc i A else 0),Fintype.sum_prod_type,map_sum]
  have f : Iio j = univ.filter (· < j) := by ext; simp
  rw [f,Finset.sum_filter,← Fintype.sum_ite_eq' j (fun i => loc i (earlier b A)),
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  simp only [apply_ite (cellMap d m L),cellMap_loc,map_zero,index_lt_pair]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,cellSpin_sum,loc_sum]
  · have h : Iio b = univ.filter (· < b) := by ext; simp
    rw [earlier,loc_sum,h,Finset.sum_filter]
    simp only [lt_self_iff_false,false_or,true_and,ite_false,ite_true,zero_add]
  · simp [h.not_gt,h.ne']

lemma insideOrder_sum (m : ℕ) :
    insideOrder V q m =
      -Complex.I • ∑ a, ∑ b : Fin m, earlier b (adM (V.T a) q) * inside b (V.T a) := by
  change reindexAlgEquiv ℂ ℂ finFunctionFinEquiv (ordered V q m) = _
  simp only [ordered,map_smul,map_sum,map_mul]
  rfl

theorem ordered_grouped (m L : ℕ) :
    cellMap d m L (ordered V q (m*L)) =
      acrossOrder V q m L + ∑ j, loc j (insideOrder V q m) := by
  rw [ordered,map_smul,map_sum,acrossOrder,insideOrder_sum]
  simp only [loc_smul,loc_sum,← Finset.smul_sum,← smul_add]
  congr 1
  rw [Finset.sum_comm (f:=fun j a =>
    ∑ b : Fin m, loc (r:=L) j (earlier b (adM (V.T a) q) * inside b (V.T a))),
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (index m L)
    (fun i => (∑ x ∈ Iio i, loc x (adM (V.T a) q)) * loc i (V.T a)),
    Fintype.sum_prod_type,map_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum]
  simp only [map_mul,cellMap_earlier,cellMap_loc,Matrix.add_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,loc_mul_loc]
  rw [cellSpin_sum (V.T a),loc_sum]

end Kpz.Yangian.Cells
