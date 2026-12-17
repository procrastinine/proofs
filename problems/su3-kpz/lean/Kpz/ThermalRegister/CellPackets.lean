import Kpz.ThermalRegister.CellResponses
import Kpz.ThermalRegister.CutCompression

/-!
# Packet bounds for the physical cuts of a quadratic ladder

Each auxiliary sweep determines one physical operator, independent
of which endpoint representation implements the sweep. The marked
spin correlation estimate controls all packet sizes and momenta for
the very same cuts, without a lower bound on the tower multiplicities.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

open Kpz.Yangian.Cells Kpz.ThermalTransport Kpz.ThermalHierarchy
namespace Cell

variable {m : ℕ} [NeZero m]

open Kpz.ThermalCurrent.ShortRoot Kpz.ThermalCurrent.Quadratic

variable {s : ℕ} {h₀ u : ℝ}


open Endpoint
open scoped InnerProductSpace

lemma quadratic_cut (B : RationalSquare V) {c : Flows} (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit (B.cellEnergy hc) β) [Nonempty α]
    (P : Quadratic V α s h₀) (hv : 0 < V.cT)
    (hχ : 0 < g.susceptibility (cellSpin (V.act v) m)) (u : ℝ) :
    ∃ X : g.PhysicalCut (cellSpin (V.act v) m),
      ThermalCurrent.Realizes (cellGate (P.gate u) m) (generator P v) X ∧
      ∀ U : Train (B.cellEnergy hc) (cellGate (P.gate u) m), U.Compresses g X.T := by
  have hf := P.cell_fresh m hv u (B.cellEnergy hc) β
  have hrot := rotate_group (rotate_generator P u v) m
  obtain ⟨train,_⟩ := (P.intertwines B u).train hc
  obtain ⟨X,h₁,h₂,h₃⟩ := hf.physicalCut train g (B.cell_conservation hc v) hχ hrot
  exact ⟨X,⟨h₁,h₂,h₃⟩,fun U => U.compresses hf.buffered (X.row h₂)⟩

set_option maxHeartbeats 1600000 in
theorem ladder_cuts (B : RationalSquare V) {c : Flows} (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit (B.cellEnergy hc) β) (T : Ladder V h₀)
    (hv : 0 < V.cT) (hx : V.act v ≠ 0) :
    ∀ᶠ Λ : ℝ in atTop, ∃ C : ℝ, 1 ≤ C ∧ ∃ R : ℕ → g.PhysicalCut (cellSpin (V.act v) m),
      (∀ s : ℕ, 1 ≤ s → ∀ k W, ‖g.equilibrium.packet k W (R s).b‖ ≤ C*(s:ℝ)^2) ∧
      (∀ (s : ℕ) (U : Train (B.cellEnergy hc) (cellGate ((T.register s).gate (Λ*s)) m)),
        U.Compresses g (R s).T) := by
  have hy : v ≠ 0 := by
    intro h
    apply hx
    simp [h,Rep.act]
  obtain ⟨i,_⟩ := Function.ne_iff.mp hy
  let ξ := B.cellEnergy hc
  let q := cellSpin (V.act v) m
  obtain ⟨S⟩ := scale_exists ξ β
  have hχ := g.susceptibility_positive q (cellSpin_trace (V.ntr_act v))
    (cellSpin_ne_zero (V.ntr_act v) hx)
  have hh : 0 < h₀ := by linarith [T.pos]
  obtain ⟨_,a,_,ha,heq⟩ := Quadratic.cell_equilibrium hv hh B hc β S
  obtain ⟨D,_,hex⟩ := expansions hv hh
  obtain ⟨M,_,hrapid⟩ := rapid_scale V hh
  let E := (Fintype.card (Index (d^m)):ℝ)*2*m*(d:ℝ)^2*(2*D)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop M,eventually_ge_atTop a⁻¹,
    packet_exists (h₀:=h₀) i.pos hv E v β S hχ] with Λ hΛ hM ha' hp
  obtain ⟨C,_,hpacket⟩ := hp
  choose R hR hU using fun s => quadratic_cut B hc g (T.register s) hv hχ (Λ*s)
  refine ⟨max 1 C,le_max_left ..,R,?_,hU⟩
  intro s hs k W
  let P := T.register s
  have hs₀ : 0 < (s:ℝ) := by positivity
  have hl : 0 < Λ := zero_lt_one.trans_le hΛ
  have hu : (s:ℝ) ≤ Λ*s := le_mul_of_one_le_left hs₀.le hΛ
  have hr := hrapid hs (mul_le_mul_of_nonneg_right hM hs₀.le)
  have ht : (s:ℝ)/(Λ*s) ≤ a := by
    rw [show (s:ℝ)/(Λ*s) = Λ⁻¹ by field_simp]
    exact (inv_le_comm₀ hl ha).mpr ha'
  obtain ⟨ρ,H,hn,_,_⟩ := heq P hs _ hu ht
  have hf := P.cell_fresh m hv (Λ*s) ξ β
  have hsym : ConservedRotations ξ (P.cell m (Λ*s)).R (P.cell m (Λ*s)).U P.T :=
    ⟨H.conserved,(P.cell m (Λ*s)).rotate⟩
  have hb := hsym.box_zero (generator_commutator P v) β
  have hj := (physical_pair (hR s) hf hχ (B.current_symmetry hc (P.rotate (Λ*s)) v) hb S
    (Quadratic.cell_limit H hv hr.large hn)).1
  exact (hpacket P hs hr (P.cell m _) (grouped_rate (hex P hs _ hu) m)
    ρ H g.equilibrium (R s).b hj k W).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Cell
end Kpz.ThermalRegister.Response
