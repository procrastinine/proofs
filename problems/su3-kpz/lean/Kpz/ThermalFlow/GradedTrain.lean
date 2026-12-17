import Kpz.ThermalFlow.SpectralTrains
import Kpz.ThermalCurrent.VertexGradeBuffer

/-!
# Endpoint bounds on cells of fixed length

The hierarchy needs only finitely many derivatives of each auxiliary
gate. A linear gap along the edges of the auxiliary graph bounds the
endpoint perturbation for every finite choice of hierarchy times.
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

omit [NeZero d] in
theorem cell_jets (h : GradedHyp X) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ hs i, i ≤ m →
      ‖BoundaryRow.jet (fun t => ((X s hs).gate (0-t)).R) (i+1)‖ ≤ B/s := by
  obtain ⟨δ,D,L,hδ,_,hg⟩ := h.clusters
  refine ⟨((m+1).factorial : ℝ) * (8*(L:ℝ))^(m+1) / δ,by positivity,?_⟩
  filter_upwards [hg,grade_scale hδ D,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/δ))] with s ha hb hc hs i hi
  obtain ⟨_,hC,hE⟩ := ha hs
  have hσ : 1 ≤ δ * s := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hc
  exact (gate_jet_bound (X s hs).labels hC.size hσ (hC.edge_gap hb.1 hb.2.1 hE) hi).trans_eq
    (by ring)

theorem cell_tangent (h : GradedHyp X) (Q : RationalSquare S.V) (hc : Periodic.width c ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ hs,
      ‖endpointTangent Q ((X s hs).gate 0) (fun t => ((X s hs).gate (0-t)).R) m c‖ ≤ B/s := by
  obtain ⟨D,hD,hd⟩ := cell_jets h m
  have h₀ := chargeCost_nonneg (Q:=Q) (m:=m) c
  refine ⟨chargeCost Q m c * (2^m * (1+D) * D),by positivity,?_⟩
  filter_upwards [hd] with s ha hs
  let K := fun t => ((X s hs).gate (0-t)).R
  have hk : BoundedJets m (deriv K) (D/s) := by
    intro i hi
    rw [jet_deriv]
    exact ha hs i hi
  have H := gate_intertwines (X s hs).labels Q 0
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [mul_div_assoc,mul_div_assoc]
  exact H.tangent_bound hc (BoundedJets.source_bound H.smooth (H.unitary 0) hs' hk)

theorem cell_slide (h : GradedHyp X) (Q : RationalSquare S.V) (hc : Periodic.width c + 1 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s hs, ∃ T : Train (Q.cellEnergy hc) (cellGate ((X s hs).gate 0) m),
      T.B * s ≤ B := by
  let a : ℕ → ℝ := fun s => if hs : 1 ≤ s then
    ‖endpointTangent Q ((X s hs).gate 0) (fun t => ((X s hs).gate (0-t)).R) m c‖ * s else 0
  obtain ⟨D,_,hd⟩ := cell_tangent h Q (Nat.le_of_succ_le hc)
  have hh : ∃ B, ∀ᶠ s : ℕ in atTop, a s ≤ B := by
    refine ⟨D,?_⟩
    filter_upwards [hd,eventually_ge_atTop 1] with s ha hs
    rw [show a s = _ from dite_eq_left hs]
    exact (le_div_iff₀ (by positivity : 0 < (s:ℝ))).mp (ha hs)
  obtain ⟨B,hB,hb⟩ := GateBounds.uniform_cost hh
  refine ⟨B,hB.le,fun s hs => ?_⟩
  obtain ⟨T,hT⟩ := (gate_intertwines (X s hs).labels Q 0).train hc
  refine ⟨T,?_⟩
  rw [hT]
  simpa only [a,dite_eq_left hs] using! hb s

end Kpz.ThermalFlow
