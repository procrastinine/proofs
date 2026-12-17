import Kpz.YangianEnergy.Drift
import Kpz.ThermalState.Coercivity

/-!
# Total spin as a sum of single-cell observables

The physical spin summed over one cell remains traceless and has
nonzero variance whenever the microscopic spin does. This allows a
sitewise coercivity estimate on the chain of cells.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic

variable {d m L : ℕ} [NeZero d]

lemma charge_trace {q : One d} (hq : ntr q = 0) : trace (charge (L := L) q) = 0 := by
  have he : ntr (charge (L := L) q) = 0 := by
    simp only [charge, ntr_sum, ntr_loc, hq, sum_const_zero]
  exact (mul_eq_zero.mp he).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

lemma charge_square {q : One d} (hq : ntr q = 0) :
    ntr ((charge (L := L) q)ᴴ * charge q) = (L:ℂ) * ntr (qᴴ * q) := by
  rw [charge, conjTranspose_sum, Finset.sum_mul, ntr_sum]
  have he (i : Fin L) :
      ntr ((loc i q)ᴴ * ∑ j, loc j q) = ntr (qᴴ*q) := by
    rw [conjTranspose_loc, Finset.mul_sum, ntr_sum, sum_eq_single i]
    · rw [loc_mul_loc, ntr_loc]
    · intro j _ hj
      rw [ntr_at (comm_loc_of_ne hj.symm qᴴ), hq, mul_zero]
    · simp
  rw [sum_congr rfl (fun i _ => he i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma charge_ne_zero [NeZero L] {q : One d} (hq : ntr q = 0) (hne : q ≠ 0) :
    charge (L := L) q ≠ 0 := by
  intro hz
  have he := charge_square (L := L) hq
  rw [hz, Matrix.mul_zero, ntr_zero] at he
  have h := (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne L))
  exact (ms_pos hne).ne' (by simp [ms,h])

namespace Cells

def cellSpin (q : One d) (m : ℕ) : One (d^m) :=
  reindex finFunctionFinEquiv finFunctionFinEquiv (charge q)

omit [NeZero d] in
theorem cellSpin_sum (q : One d) (m : ℕ) : cellSpin q m = ∑ a : Fin m, inside a q := by
  change reindexAlgEquiv ℂ ℂ finFunctionFinEquiv (∑ a : Fin m, loc a q) = _
  rw [map_sum]
  rfl

omit [NeZero d] in
lemma cellSpin_star {q : One d} (hq : qᴴ = q) :
    (cellSpin q m)ᴴ = cellSpin q m := by
  rw [cellSpin, conjTranspose_reindex, charge_star hq]

lemma cellSpin_trace {q : One d} (hq : ntr q = 0) :
    trace (cellSpin q m) = 0 := by
  rw [cellSpin, trace_change, charge_trace hq]

lemma cellSpin_ne_zero [NeZero m] {q : One d} (hq : ntr q = 0) (hne : q ≠ 0) :
    cellSpin q m ≠ 0 := by
  intro he
  exact charge_ne_zero (L := m) hq hne
    ((reindexAlgEquiv ℂ ℂ finFunctionFinEquiv).injective (he.trans (map_zero _).symm))

omit [NeZero d] in
theorem charge_grouped (q : One d) :
    reindex (pack d m L) (pack d m L) (charge q) = charge (cellSpin q m) := by
  change cellMap d m L (charge q) = _
  rw [charge, map_sum, ← Equiv.sum_comp (index m L), Fintype.sum_prod_type, charge, cellSpin_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [loc_sum]
  exact sum_congr rfl fun a _ => cellMap_loc p a q

end Cells

end Kpz.Yangian
