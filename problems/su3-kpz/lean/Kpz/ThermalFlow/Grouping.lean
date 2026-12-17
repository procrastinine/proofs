import Kpz.ThermalFlow.Observation
import Kpz.ThermalCurrent.VertexQuadraticCell

/-!
# The singleton loss of a cell

A tracial cell propagates the spin through a product of tracial
one-site channels. Hilbert–Schmidt contraction therefore transfers
a lower bound for the loss with its original constant, even when
the cell Hamiltonian contains many-site terms.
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

open Kpz.Yangian.Cells ThermalCurrent.Quadratic

namespace ScalarRegister

variable {m : ℕ} {V : Rep G (Fin d)} {ξ : Bond (d^m)}

omit [Nonempty α] in
def site (B : SpinInput η V v A R) : ScalarRegister η V.T v A R :=
  ⟨⟨invariant_conserves_basis B.bond B.inv,B.rot⟩,B.sec,B.coef,B.dir⟩

omit [Nonempty α] in
def cell (B : SpinInput η V v A R) (hc : ∀ i, ξ.Conserves (cellSpin (V.T i) m)) :
    ScalarRegister ξ (fun i => cellSpin (V.T i) m) v A (cellGate R m) :=
  ⟨ConservedRotations.cell hc B.rot,B.sec,B.coef,B.dir⟩

omit [Nonempty α] in
lemma singleton_eq (h : ScalarRegister η U v A R) (β : ℝ) :
    singleton R (A.act v) = through η β R (A.act v) 0 • A.act v := by
  rw [← Mixing.mixed_one]
  change contract (1 : Obs d 1) (registerSweep R (A.act v) 1) = _
  rw [← state_singleton η β]
  exact h.transmit (interval η R β 0)

theorem single_loss [NeZero m] (B : SpinInput η V v A R)
    (hc : ∀ i, ξ.Conserves (cellSpin (V.T i) m)) (β β' : ℝ) :
    1 - ‖through η β R (A.act v) 0‖^2 ≤ 1 - ‖through ξ β' (cellGate R m) (A.act v) 0‖^2 := by
  have he := singleton_cell_le R m (A.act v)
  rw [(cell B hc).singleton_eq β',(site B).singleton_eq β,hn_smul,hn_smul,mul_pow,mul_pow] at he
  have hp : 0 < hn (A.act v) :=
    (hn_nonneg _).lt_of_ne fun h => (site B).spin_ne (hn_eq_zero h.symm)
  exact sub_le_sub_left (le_of_mul_le_mul_right he (sq_pos_of_pos hp)) _

end ScalarRegister

variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep G (ι s)} {R₀ : ∀ s, 1 ≤ s → Gate (ι s) d}
    {m : ℕ} [NeZero m] {V : Rep G (Fin d)} {ξ : Bond (d^m)}

theorem cell_packet (g : GibbsLimit ξ β) (H : ℕ → g.PhysicalCut (cellSpin (V.act v) m))
    (hc : ∀ i, ξ.Conserves (cellSpin (V.T i) m))
    (hp : 0 < g.susceptibility (cellSpin (V.act v) m))
    (he : ∀ s hs, Summable (weightedStep ξ β (cellGate (R₀ s hs) m)))
    (hl : SingletonLoss η β V v A₀ R₀)
    (hH : ∀ s hs, Realizes (cellGate (R₀ s hs) m) ((A₀ s).act v) (H s)) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, 1 ≤ s → ∀ k W,
      ‖g.equilibrium.packet k W (H s).b‖ ≤ B*(s:ℝ)^2 := by
  obtain ⟨T⟩ := scale_exists ξ β
  let L := law ξ β T
  obtain ⟨c,Z,hc',h⟩ := hl
  let D := 2 / (c * L.w 0)
  have hd : 0 < D := div_pos (by norm_num) (mul_pos hc' (L.wpos _))
  refine packet_prefix (B := Real.sqrt (2 * (Z^2/g.susceptibility (cellSpin (V.act v) m)) *
    (L.widthMoment 1 + D * L.c⁻¹))) (fun s hs => (hH s hs).packet_fixed hp (he s hs)) ?_
  filter_upwards [h,eventually_ge_atTop 1] with s ha hs k W
  obtain ⟨⟨B⟩,hb,hg⟩ := ha hs
  have hsym := CurrentSymmetry.cell hc B.rot (CommutatorDirection.of_act V v)
  have hgap := hg.trans (mul_le_mul_of_nonneg_left (ScalarRegister.single_loss B hc β β)
    (sq_nonneg _))
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have he' := zero_lt_one.trans_le hs'
  have ha := (ScalarRegister.cell B hc).packet (hH s hs) (GateBounds.fresh (he s hs)) hp hsym T
    (GateBounds.gap_singleton L hc' hgap) (by positivity) hd k W
  simpa only [one_mul,one_pow,mul_one] using
    FamilySize.packet_size (Λ := 1) L hs' hd hp (norm_nonneg _) hb
      (by simpa only [one_mul] using ha)

end Kpz.ThermalFlow
