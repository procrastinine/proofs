import Kpz.YangianBoundary.CellOrder
import Kpz.YangianBoundary.CellArrays

/-!
# Encoding both classes of ordered pairs by one finite array

Different cells contribute strictly ordered pairs of cell sites.
The second class contributes pairs at the same cell and orders
the microscopic sites inside that cell.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

variable {N d m L : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) (q : One d)

abbrev PairClass (N m : ℕ) := Fin N ⊕ (Fin N × Fin m)

def pairFirst (m : ℕ) : PairClass N m → One (d^m)
  | .inl a => cellSpin (adM (V.T a) q) m
  | .inr (a,b) => earlier b (adM (V.T a) q)

def pairLast (m : ℕ) : PairClass N m → One (d^m)
  | .inl a => cellSpin (V.T a) m
  | .inr (a,b) => inside b (V.T a)

def pairIndices (x : PairClass N m) (n : ℕ) (j : Fin (edges n+1)) : Finset (Fin (edges n+1)) :=
  match x with
  | .inl _ => Iio j
  | .inr _ => {j}

theorem ordered_array (m n : ℕ) :
    cellMap d m (edges n+1) (ordered V q (m*(edges n+1))) =
      orderedArray (pairFirst V q m) (pairLast V m) pairIndices n := by
  rw [ordered_grouped,orderedArray,Fintype.sum_sum_type,smul_add]
  congr 1
  · simp only [acrossOrder,pairFirst,pairLast,pairIndices,Finset.sum_mul]
  · rw [Fintype.sum_prod_type]
    simp only [insideOrder_sum,loc_smul,loc_sum,← Finset.smul_sum,
      pairIndices,Finset.sum_singleton,pairFirst,pairLast,loc_mul_loc]
    congr 1
    rw [Finset.sum_comm]
    exact sum_congr rfl fun a _ => Finset.sum_comm

def insideMap (d : ℕ) (a : Fin m) : One d →ₗ[ℂ] One (d^m) :=
  (reindexAlgEquiv ℂ ℂ finFunctionFinEquiv).toLinearMap.comp (locL a)

lemma inside_apply (a : Fin m) (A : One d) : insideMap d a A = inside a A := rfl

lemma inside_action (a : Fin m) (A B : One d) :
    adM (cellSpin A m) (inside a B) = inside a (adM A B) := by
  let f := reindexAlgEquiv ℂ ℂ (finFunctionFinEquiv (m:=d) (n:=m))
  change adM (f (∑ i,loc i A)) (f (loc a B)) = f (loc a (adM A B))
  rw [← total_ad,ad_apply,ad_apply,map_sub,map_mul,map_mul]

end Kpz.Yangian.Cells
