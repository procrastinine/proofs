import Kpz.ThermalPressure.ScaleResponse
import Kpz.ThermalFlow.NormalizeFlow

/-!
# Both thermal estimates for every rational square in its original metric
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian
open Kpz.Setting Kpz.ThermalTransport Kpz.ThermalCurrent Kpz.ThermalHierarchy
open Kpz.Rows Kpz.Rows.Finite Kpz.ThermalState
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RationalSquare

open RootConstruction Periodic Cells

variable {N d m n : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {v : Fin N → ℝ} {c : Flows}

/-- Every nonzero spin direction of a regular rational square admits
the two thermal estimates for every finite combination of its charges.
Rescaling the generators changes neither the cell Hamiltonian nor the
spin inserted in the physical correlation. -/
theorem hierarchy_estimates : Q.HierarchyUpper ∧ Q.HierarchyResponses := by
  by_cases h : ∃ v, V.act v ≠ 0
  · obtain ⟨v,hv⟩ := h
    have hy : v ≠ 0 := fun e => hv (by rw [e,V.act_zero])
    have hd := Kpz.Experiment.two_le_of_traceless hv (V.trace_act v)
    obtain ⟨t,ht,hg⟩ := rows_of_test hd Q.herm Q.invariant hy two_ne_zero (Q.test v)
    have hv' : (Rescale.representation V ht.ne').act (t⁻¹ • v) ≠ 0 := by
      rw [Rescale.observable]; exact hv
    obtain ⟨hr,hu⟩ := Range.normalized_rows (Rescale.forward ht.ne' Q) hv' hg
    exact ⟨Rescale.restore_upper ht.ne' Q hu, Rescale.restore_responses ht.ne' Q hr⟩
  constructor <;> intro c m _ hc v hv <;> exact (h ⟨v,hv⟩).elim

end Kpz.Yangian.RationalSquare
