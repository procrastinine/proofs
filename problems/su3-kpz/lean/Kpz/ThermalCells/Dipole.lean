import Kpz.ThermalCells.CellCharge
import Kpz.YangianEnergy.CurrentTerm
import Kpz.YangianEnergy.CellSpin

/-!
# Position-weighted spin and the total current

On a segment free of the periodic seam the current of a conserved
local interaction is its commutator with the spin dipole. The choice
of origin is immaterial. Taking it at the cell boundary gives the
coefficients used in the microscopic continuity equation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalTransport
open scoped Kronecker Matrix.Norms.L2Operator

namespace Kpz.Yangian
open Cells Periodic

variable {d m L : ℕ} [NeZero d] [NeZero m] [NeZero L] {q : One d}

namespace Periodic

omit [NeZero d] [NeZero m] [NeZero L] in
lemma partial_sums {H : Type*} [NormedAddCommGroup H] (m : ℕ) (a : ℕ → H) :
    (∑ i ∈ range m, ∑ j ∈ range (i+1), a j) = ∑ j : Fin m, (m-j.val) • a j.val := by
  rw [Finset.sum_range,← Equilibrium.Balance.through_sum (fun j : Fin m => a j.val)]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  exact Finset.sum_bij (fun j _ => j.val)
    (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (mem_Iic.mp hj))))
    (fun _ _ _ _ he => Fin.ext he)
    (fun j hj => ⟨⟨j,by have := mem_range.mp hj; omega⟩,
      mem_Iic.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ (mem_range.mp hj))),rfl⟩)
    (fun _ _ => rfl)

def dipole (r : ℕ) (q : One d) : ChainOp d L :=
  ∑ j : Fin L, ((j.val:ℂ) - r) • loc j q

omit [NeZero d] [NeZero m] [NeZero L] in
lemma dipole_move {M : ChainOp d L} (hc : Commute M (charge q)) (r s : ℕ) :
    adM M (dipole r q) = adM M (dipole s q) := by
  have he : (dipole r q : ChainOp d L) = dipole s q + ((s:ℂ)-r) • charge q := by
    unfold dipole charge
    rw [Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul,sub_add_sub_cancel]
  rw [he,map_add,map_smul,ad_eq_zero hc.eq,smul_zero,add_zero]

omit [NeZero m] [NeZero d] in
lemma segment_dipole {i : Fin L} {M : ChainOp d L} (hl : Local i m M)
    (hi : i.val + m ≤ L) (q : One d) :
    adM M (dipole (i.val+m) q) =
      ∑ j : Fin m, -((m-j.val) • adM M (loc (i+(j.val:Fin L)) q)) := by
  unfold dipole
  rw [map_sum]
  have hv (j : Fin m) : (i+(j.val:Fin L)).val = i.val + j.val := by
    rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show j.val < L by omega),
      Nat.mod_eq_of_lt (by omega)]
  symm
  trans ∑ j ∈ (Periodic.segment i m).toFinset, adM M (((j.val:ℂ) - (i.val+m:ℕ)) • loc j q)
  · refine sum_bij (fun j _ => i+(j.val:Fin L)) (fun j _ => List.mem_toFinset.mpr (mem_segment.mpr ⟨j,rfl⟩))
      (fun j _ k _ h => Fin.ext (by have := congrArg Fin.val h; rw [hv,hv] at this; omega))
      (fun j hj => ?_) (fun j _ => ?_)
    · obtain ⟨k,hk⟩ := mem_segment.mp (List.mem_toFinset.mp hj)
      exact ⟨k,mem_univ _,hk⟩
    · rw [map_smul,hv,← Nat.cast_smul_eq_nsmul ℂ,← neg_smul]
      congr 1
      rw [Nat.cast_sub j.isLt.le,Nat.cast_add,Nat.cast_add]
      ring
  · refine sum_subset (subset_univ _) ?_
    intro j _ hj
    rw [map_smul,ad_eq_zero (hl.away (fun e => hj (List.mem_toFinset.mpr e)) q).symm.eq,smul_zero]

omit [NeZero m] [NeZero d] in
theorem anchored_dipole {i : Fin L} {M : ChainOp d L}
    (hl : Local i m M) (hc : Commute M (charge q)) (hi : i.val + m ≤ L) (r : ℕ) :
    anchored m M i q = Complex.I • adM M (dipole r q) := by
  rw [anchored,dipole_move hc r (i.val+m),segment_dipole hl hi,
    ← Finset.smul_sum,← map_sum,partial_sums m (fun t => loc (i+(t:Fin L)) q),map_sum]
  simp only [map_nsmul,Finset.sum_neg_distrib,smul_neg,neg_smul]

end Periodic
end Kpz.Yangian
