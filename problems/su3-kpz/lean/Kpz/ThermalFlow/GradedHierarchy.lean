import Kpz.ThermalFlow.GradedExterior
import Kpz.ThermalFlow.FlowRows
import Kpz.ThermalFlow.HierarchyUpper
import Kpz.ThermalCurrent.GradedSite

/-!
# A graded site supplies both estimates for the hierarchy

Choose the rational exchange interaction to obtain the probes.
The same probes work after grouping for every finite linear
combination of the hierarchy, and for all thermal parameters.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open Kpz.ThermalHierarchy Kpz.ThermalVertex Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {N d m : ℕ} [NeZero d] [NeZero m] {S : Kpz.LaxFamily.Setting N d}
    {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)}
    {c : Flows} {β : ℝ} {v : Fin N → ℝ}

omit [NeZero m] in
theorem graph_hierarchy (Q : RationalSquare S.V)
    (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)) (hw : Growth (S:=S) A) :
    Q.HierarchyResponses :=
  fun hc _ hv _ => flow_responses Q hc _ X hw hv

omit [NeZero m] in
theorem graded_hierarchy (Q : RationalSquare S.V) (hf : GradedHyp X) :
    Q.HierarchyUpper ∧ Q.HierarchyResponses :=
  ⟨fun hc _ hv β => (graded_packets hf Q hc hv β).spinUpper,
    graph_hierarchy Q X hf.growth⟩

end Kpz.ThermalFlow

namespace Kpz.ThermalCurrent.GradedSite

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {v : Fin N → ℝ}

set_option maxHeartbeats 700000 in
theorem hierarchy (rows : GradedSite V) (Q : RationalSquare V) (hv : V.act v ≠ 0) :
    Q.HierarchyUpper ∧ Q.HierarchyResponses := by
  have hy : v ≠ 0 := fun e => hv (by rw [e,Rep.act_zero])
  have hd := Kpz.Experiment.two_le_of_traceless hv (V.trace_act v)
  obtain ⟨D,inst,A,X,hf⟩ := rows hd Q.h8 Q.herm Q.invariant v 2 hy two_ne_zero (Q.test v)
  exact Kpz.ThermalFlow.graded_hierarchy
    (S:=(Q.test v).setting hd Q.herm Q.invariant hy two_ne_zero)
    (ι:=fun s => Fin (D s)) (A:=A) (X:=X) Q hf

end Kpz.ThermalCurrent.GradedSite
