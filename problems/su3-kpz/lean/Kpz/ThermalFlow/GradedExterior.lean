import Kpz.ThermalFlow.ExteriorCost
import Kpz.ThermalFlow.CellAssembly

/-!
# Current packets for a finite hierarchy with graded probes

The hypotheses are placed on a single microscopic site. There is
no extra symmetry condition on higher flows. The current estimate
is uniform in the length to the right and in the real temperature
parameter of the free interval.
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

open Turn Sparse

set_option maxHeartbeats 1100000 in
theorem graded_exterior (h : GradedHyp X) (Q : RationalSquare S.V)
    (hc : Periodic.width c + 1 ≤ m) (v : Fin N → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ hs β p x k,
      let n := x+1+(k+1)
      let η := Q.cellEnergy hc
      let q := cellSpin (S.V.act v) m
      let R := cellGate ((X s hs).gate 0) m
      ‖contract (freeState η β n) (swept (R.pow p)
        (padL (d^m) 0 n x 2 (η.jcur2 q)))‖ ≤
          C * (p:ℝ)^2 * (↑(x+1:ℕ):ℝ)^3 / (s:ℝ)^2 := by
  obtain ⟨δ,B,_,hδ,hB,hg⟩ := h.clusters
  obtain ⟨D,hD,ht⟩ := cell_tangent h Q (Nat.le_of_succ_le hc)
  let F := fun b => cellSpin (S.V.T b) m
  let q := cellSpin (S.V.act v) m
  refine ⟨_,exteriorCost_nonneg S.V m F q hD hB hδ,?_⟩
  filter_upwards [hg,ht] with s hs₀ hs₁ hs β p x k
  obtain ⟨g,hC,_⟩ := hs₀ hs
  have hr := ConservedRotations.cell (Q.conserves_cell hc) ((X s hs).rotates 0)
  have hu := gate_intertwines (X s hs).labels Q 0
  obtain ⟨H,hH,he⟩ := rotating_entry (A:=A s) (F:=F) rfl
    (hu.relation (Nat.le_of_succ_le hc)) hr (fun b => cellSpin_star (S.V.herm b))
    (gate_tangent (X s hs).labels Q (Nat.le_of_succ_le hc) 0)
  have hs' : 0 < (s:ℝ) := by positivity
  have hδ' := mul_pos hδ hs'
  have hm := meanLoss_nonneg S.V (m*(x+1)) (by positivity : 0 ≤ Real.pi*B/(δ*s))
    (div_nonneg (pairFlowCost_nonneg S.V hB) hδ'.le)
  have hl : 0 ≤ Turn.cost S.V * (↑(m*(x+1):ℕ):ℝ) * (Real.pi/(δ*s)) := by
    have := Turn.cost_nonneg S.V
    positivity
  have hh := free_estimate (Q.conserves_direction hc v)
    (rotate_group (GateBounds.charge ((X s hs).rotates 0) v) m)
    hr he β x k p hm hl (by
      intro P hp hn hi γ _ _ _ f
      exact graded_cell_mean hC S.cV_pos.ne' hδ' hB hp hn hi f)
  exact hh.trans (rate S.V m (x+1) p F q hB hδ hs' (by omega)
    (H.local_term x false).nonneg (hH.trans_le (hs₁ hs)))

theorem graded_packets (h : GradedHyp X) (Q : RationalSquare S.V)
    (hc : Periodic.width c + 1 ≤ m) (hv : S.V.act v ≠ 0) (β : ℝ) :
    (Q.cellLimit hc β).PhysicalPackets (cellSpin (S.V.act v) m) := by
  obtain ⟨C,hC,hh⟩ := graded_exterior h Q hc v
  refine graded_packets_of_exterior h Q hc hv β ⟨C,5,hC,?_⟩
  filter_upwards [hh] with s ha hs
  refine Or.inr ?_
  intro p _ k _ n x hx hn
  obtain ⟨l,rfl⟩ : ∃ l, n = x+1+(l+1) := ⟨n-(x+2),by omega⟩
  refine (ha hs β p x l).trans ?_
  rw [mul_assoc C,show (5:ℕ) = 2+3 by decide,pow_add]
  gcongr <;> omega

end Kpz.ThermalFlow

