import Kpz.ThermalFlow.Grouping
import Kpz.ThermalFlow.FreeExterior
import Kpz.ThermalCurrent.GateWindows
import Kpz.ThermalCells.CellRows

/-!
# From finite cell estimates to the thermal packet bound

Commuting microscopic sweeps induce commuting sweeps on cells.
The size of a physical packet follows from the one-site spin loss.
All other estimates are imposed on the actual blocked Hamiltonian.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α}
    {η : Bond d} {β : ℝ} {R : Gate α d} {v : Fin N → ℝ} {q : One d}
    {U : Fin N → One d}

open Kpz.Yangian.Cells

variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep G (ι s)} {R₀ : ∀ s, 1 ≤ s → Gate (ι s) d}
    {m : ℕ} [NeZero m] {V : Rep G (Fin d)} {ξ : Bond (d^m)}

omit [NeZero m] in
private theorem cuts (g : GibbsLimit ξ β) (hc : ξ.Conserves (cellSpin (V.act v) m))
    (hp : 0 < g.susceptibility (cellSpin (V.act v) m))
    (hr : ∀ s hs, Rotates (R₀ s hs) (A₀ s) V)
    (T : ∀ s hs, Train ξ (cellGate (R₀ s hs) m))
    (he : ∀ s hs, Summable (weightedStep ξ β (cellGate (R₀ s hs) m))) :
    ∃ H : ℕ → g.PhysicalCut (cellSpin (V.act v) m),
      ∀ s hs, Realizes (cellGate (R₀ s hs) m) ((A₀ s).act v) (H s) := by
  have h (s : ℕ) (hs : 1 ≤ s) : ∃ C : g.PhysicalCut (cellSpin (V.act v) m),
      Realizes (cellGate (R₀ s hs) m) ((A₀ s).act v) C := by
    obtain ⟨C,h₁,h₂,h₃⟩ := (GateBounds.fresh (he s hs)).physicalCut (T s hs) g hc hp
      (rotate_group (GateBounds.charge (hr s hs) v) m)
    exact ⟨C,h₁,h₂,h₃⟩
  have h' (s : ℕ) : ∃ C : g.PhysicalCut (cellSpin (V.act v) m), ∀ hs,
      Realizes (cellGate (R₀ s hs) m) ((A₀ s).act v) C := by
    by_cases hs : 1 ≤ s
    · obtain ⟨C,hC⟩ := h s hs
      exact ⟨C,fun _ => hC⟩
    · obtain ⟨C,_⟩ := h 1 le_rfl
      exact ⟨C,fun hh => (hs hh).elim⟩
  choose H hH using h'
  exact ⟨H,hH⟩

theorem packets (g : GibbsLimit ξ β) (hc : ∀ i, ξ.Conserves (cellSpin (V.T i) m))
    (hq : ξ.Conserves (cellSpin (V.act v) m))
    (hp : 0 < g.susceptibility (cellSpin (V.act v) m))
    (hr : ∀ s hs, Rotates (R₀ s hs) (A₀ s) V)
    (hl : SingletonLoss η β V v A₀ R₀)
    (hT : ∃ B : ℝ, 0 ≤ B ∧ ∀ s hs, ∃ T : Train ξ (cellGate (R₀ s hs) m), T.B * s ≤ B)
    (hm : ∀ s t hs ht n (X : Obs d n),
      (R₀ s hs).TcU ((R₀ t ht).TcU X) = (R₀ t ht).TcU ((R₀ s hs).TcU X))
    (hbuf : BufferBounds ξ β (fun s hs => cellGate (R₀ s hs) m))
    (hi : ∃ C θ : ℝ, ∃ p : ℕ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, ∀ hs,
        InsideBound ξ β (cellSpin (V.act v) m) (cellGate (R₀ s hs) m) s C θ p)
    (ho : ∃ D : ℝ, ∃ e : ℕ, 0 ≤ D ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      Exterior ξ β (cellSpin (V.act v) m) (cellGate (R₀ s hs) m) s D e) :
    g.PhysicalPackets (cellSpin (V.act v) m) := by
  obtain ⟨K,P,hK,hP⟩ := hbuf
  obtain ⟨B,hB,hT⟩ := hT
  choose T ht using hT
  have hsum (s : ℕ) (hs : 1 ≤ s) :=
    (hP s hs).1.summable hK hs (weightedStep_nonneg ξ β _)
  obtain ⟨H,hH⟩ := cuts g hq hp hr T hsum
  obtain ⟨F,_,hf⟩ := cell_packet g H hc hp hsum hl hH
  have hR (s : ℕ) (hs : 1 ≤ s) := GateBounds.register (hH s hs) hs hB
    (T s hs) (ht s hs) hK (hP s hs).1 (hP s hs).2
  refine GibbsLimit.physicalPackets_of_blocks H (hK.trans_le (le_max_left ..)) hR ?_
    (fun k s hs => Eventually.of_forall (hf s hs k)) ?_
  · intro s t hs ht'
    exact GibbsLimit.PhysicalCut.row_commute (T s hs) (T t ht') _ _
      (hH s hs).action (hH t ht').action (commuting_cells _ _ (hm s t hs ht') m)
  obtain ⟨C,θ,p,hC,hθ,hθ',hI⟩ := hi
  obtain ⟨D,e,hD,hO⟩ := ho
  refine ⟨B,C,D,θ,p,e,hB,hC,hD,hθ,hθ',?_⟩
  filter_upwards [eventually_ge_atTop 1,hI,hO] with s hs h₁ h₂
  exact ⟨ι s,_,_,inferInstance,cellGate (R₀ s hs) m,T s hs,
    CurrentSymmetry.cell hc (hr s hs) (CommutatorDirection.of_act V v),
    (hH s hs).action,ht s hs,h₁ hs,h₂ hs⟩

end Kpz.ThermalFlow
