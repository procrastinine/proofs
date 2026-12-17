import Kpz.ThermalFlow.CellResponse
import Kpz.ThermalFlow.GradedTrain
import Kpz.ThermalCurrent.VertexReachCells
import Kpz.ThermalVertex.GraphResponse
import Kpz.ThermalVertex.UniformGate

/-!
# Selection of a fast row in each cell

Finite absorption at one rapidity and quadratic growth of the spin
variance suffice. The selection avoids the exceptional parameters of
each individual finite graph. No uniform bound on their number, nor
any assumption on spectral bands, is used here.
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

theorem graph_fresh {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Rep S.𝔤 α} (Y : AbsorbingGraph S A) (ξ : Bond (d^m)) (β : ℝ) :
    ∀ᶠ u : ℝ in cofinite, Fresh ξ β (cellGate (Y.gate u) m) := by
  obtain ⟨_,w,hz,hw,hs,_⟩ := Y.absorption
  filter_upwards [spectral_absorbs Y.labels Y.Sec w hz hw hs] with u hu
  obtain ⟨L,hL,h⟩ := hu
  exact fresh_of_absorbs ξ β (Reach.cell_absorbs h (Real.sqrt_nonneg _) m)
    (mul_pos (half_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)))
      (Nat.cast_pos.mpr (NeZero.pos m))) hL

def Growth (A : ∀ s, Rep S.𝔤 (ι s)) : Prop :=
  ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ s : ℕ in atTop,
    lo*(s:ℝ)^2 ≤ (A s).cT ∧ (A s).cT ≤ hi*(s:ℝ)^2

theorem spectral_rows (Q : RationalSquare S.V) (hc : Periodic.width c + 1 ≤ m)
    (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)) (hw : Growth (S:=S) A)
    (hv : S.V.act v ≠ 0) (β : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ Λ : ℝ in atTop, ∀ᶠ s : ℕ in atTop, ∃ R : Gate (ι s) d,
      Nonempty (Train (Q.cellEnergy hc) (cellGate R m)) ∧
      Fresh (Q.cellEnergy hc) β (cellGate R m) ∧
      Nonempty (SpinInput (Periodic.openBond S.h_herm) S.V v (A s) R) ∧
      Good S.V v (A s) R s Λ B := by
  obtain ⟨lo,hi,hlo,h⟩ := hw
  obtain ⟨K,f,hK,hf,ha⟩ := quadratic_growth A hlo h
  have hy : v ≠ 0 := fun e => hv (by rw [e,Rep.act_zero])
  obtain ⟨B,L,hB,hL,hg⟩ := uniformGate Q.singleSpin S.cV_pos hy hK hf
  refine ⟨8*B,hB.trans (le_mul_of_one_le_left (by positivity) (by norm_num)),?_⟩
  filter_upwards [eventually_ge_atTop L] with Λ hΛ
  filter_upwards [ha,eventually_ge_atTop 1] with s hh hs
  obtain ⟨hb,he⟩ := hh
  let Y := X s hs
  obtain ⟨Λ',hl,hu,hf'⟩ := avoid (graph_fresh Y (Q.cellEnergy hc) β)
    (by positivity : 0 < (s:ℝ)) (hL.trans hΛ)
  have hp : 0 < (A s).cT := lt_of_lt_of_le (by positivity) he
  have hn := hg _ (A s) _ s Λ' hs (hΛ.trans hl) hb he ⟨Y.Sec⟩ (Y.intertwines _)
  obtain ⟨T,_⟩ := (gate_intertwines Y.labels Q (Λ'*s)).train hc
  exact ⟨Y.gate _,⟨T⟩,hf',Y.input rfl hv hp _,hn.rescale (hL.trans hΛ) hl hu⟩

end Kpz.ThermalFlow

