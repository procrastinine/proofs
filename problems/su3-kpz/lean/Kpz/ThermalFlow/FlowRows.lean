import Kpz.ThermalFlow.SpectralRows

/-!
# The lower response for all finite hierarchy Hamiltonians

A family of absorbing graphs with quadratic variance supplies the
fast rows. The overlap may vanish. Its nonvanishing is needed only
when the response is used to establish a positive lower bound.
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

open scoped InnerProductSpace

set_option maxHeartbeats 1100000 in
theorem flow_responses (Q : RationalSquare S.V) (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit (Q.cellEnergy hc) β)
    (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)) (hw : Growth (S:=S) A)
    (hv : S.V.act v ≠ 0) :
    g.PhysicalResponses (cellSpin (S.V.act v) m)
      (Kpz.ThermalHierarchy.overlap (Q.moment v) S.𝔤.Cadj c β:ℂ) := by
  let η := Q.cellEnergy hc
  obtain ⟨T⟩ := scale_exists η β
  let L := law η β T
  let q := cellSpin (S.V.act v) m
  let χ := g.susceptibility q
  have hp : 0 < χ := g.susceptibility_positive q (cellSpin_trace (S.V.ntr_act v))
    (cellSpin_ne_zero (S.V.ntr_act v) hv)
  have hL : 0 < L.c := L.cpos
  obtain ⟨B,hB,hR⟩ := spectral_rows Q hc X hw hv β
  obtain ⟨D,hd⟩ := costs (B*m^3) η q L χ (Kpz.ThermalHierarchy.overlap (Q.moment v) S.𝔤.Cadj c β)
  have hm := NeZero.pos m
  refine ⟨L.c⁻¹/χ * (B*m^3)⁻¹,D,by positivity,hd.positive,?_⟩
  filter_upwards [eventually_ge_atTop 1,hR] with Λ hΛ hr
  have hh : ∀ᶠ s : ℕ in atTop, ∃ C : g.PhysicalCut q, ∃ R : Gate (ι s) d,
      Fresh η β (cellGate R m) ∧
      Nonempty (SpinInput (Periodic.openBond S.h_herm) S.V v (A s) R) ∧
      Good S.V v (A s) R s Λ B ∧ Realizes (cellGate R m) ((A s).act v) C := by
    filter_upwards [hr] with s h'
    obtain ⟨R,⟨U⟩,hf,⟨Y⟩,hg⟩ := h'
    obtain ⟨C,hc',hb,hq⟩ := hf.physicalCut U g (Q.cell_conservation hc v) hp
      (rotate_group (rotates_act Y.rot v) m)
    exact ⟨C,R,hf,⟨Y⟩,hg,⟨hc',hb,hq⟩⟩
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 (hh.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Λ^2))))
  have hn : Nonempty (g.PhysicalCut q) := (hs₀ s₀ le_rfl).1.nonempty
  have hu (s : ℕ) (hs : s₀ ≤ s) := (hs₀ s hs).1
  choose! C hC using hu
  refine ⟨packetCost B L D χ Λ,1/Λ^2,packetCost_pos ..,by positivity,
    s₀,C,Eventually.of_forall fun k s hs hk => ?_⟩
  obtain ⟨R,hf,⟨Y⟩,hg,he⟩ := hC s hs
  obtain ⟨hW,hj,hb⟩ := cell_response Q hc S.cV_pos g hg Y hp T hd hΛ (hs₀ s hs).2 hk hf he
  exact ⟨Eventually.of_forall hW,hj,hb⟩

end Kpz.ThermalFlow
