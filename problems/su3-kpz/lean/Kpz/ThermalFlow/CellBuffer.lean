import Kpz.ThermalFlow.CellPower
import Kpz.ThermalFlow.GradedTrain

/-!
# The register estimate for an invariant finite-range flow

A thermal block on grouped sites can have a reducible physical
representation. The triangular estimate only uses the register
decomposition, which is unchanged by grouping. The tracial absorption
time of one cell is bounded by that of one site.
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

open Real

variable {ξ : Bond (d^m)}

theorem cell_buffer (h : GradedHyp X) (hc : ∀ i, ξ.Conserves (cellSpin (S.V.T i) m))
    (β : ℝ) :
    ∃ K : ℝ, ∃ p' : ℕ, 0 < K ∧ ∀ᶠ s in atTop, ∀ hs,
      BufferDecay K p' s (weightedStep ξ β (cellGate ((X s hs).gate 0) m)) ∧
      BufferDecay K p' s (reverseWeight ξ β (cellGate ((X s hs).gate 0) m)) := by
  obtain ⟨I,inst,κ,q,hκ,hq,hD⟩ := h.dual
  obtain ⟨T,hT,hm⟩ := h.absorption
  obtain ⟨p,hp⟩ := h.dimension
  obtain ⟨l,hl⟩ := RootSteps.uniform S.𝔤 hκ hq
  obtain ⟨c,H,hc',hH,hr⟩ := thermal_rate ξ β
  let r := Fintype.card I
  let K := max 1 (max (Kpz.ThermalRegister.cost ξ β H * (2*T)^(2*r)) (T/c))
  have hk : Kpz.ThermalRegister.cost ξ β H * (2*T)^(2*r) ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hk' : T/c ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,degree (max p l) r,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hm,hp,hD] with s htime hsize hdual hs
  obtain ⟨Sec,e,hcas,⟨C⟩⟩ := hdual
  let L := C.leading hκ hq
  have hb : GradeBounds (A:=A s) Sec L.grade L.D (((s:ℝ)+1)^l) r :=
    ⟨fun i => Nat.sub_le _ _,fun i => (hl C i).1,fun i => (hl C i).2⟩
  have hd : Fintype.card (ι s) ≤ (s+1)^(max p l) :=
    hsize.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have hM : Absorbs (A:=A s) Sec ((X s hs).gate 0) (T*(s:ℝ)^2*log (2*s)) := by
    obtain ⟨ha,t,hz,hn,ht,ht'⟩ := ((X s hs).absorption.reorder Sec)
    exact ⟨ha.trans (htime hs),t,hz,hn,ht,fun i => (ht' i).trans (htime hs)⟩
  have hrot : Rotates ((X s hs).gate 0) (A s) S.V := spectral_rotates (X s hs).labels 0
  have hsym := symmetric_cells hc hrot β
  have hs₀ := tracial_reverse (Sec:=Sec) hsym (spectral_skew_zero (X s hs).labels)
  obtain ⟨⟨F⟩,⟨J⟩⟩ := hb.both_of_blocks β hsym
    (fun {n} => cell_grades (spectral_graded (X s hs).labels 0 L) n) hs₀ hM.1
    (cell_time hrot hsym hM)
  exact hb.buffer hsym F J hc' hH.le hr hs (pow_le_pow_right₀ (by simp) (le_max_right ..))
    hd hT hk hk'

end Kpz.ThermalFlow
