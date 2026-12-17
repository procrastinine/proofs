import Kpz.ThermalFlow.CellLoss

/-!
# Scalar renewal response to a finite hierarchy

All renewal probabilities are taken in the thermal state of the
specified hierarchy Hamiltonian. Each step is a whole cell, while
the coefficient detected by the current is the microscopic overlap.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open Kpz.ThermalHierarchy Kpz.ThermalVertex Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

open scoped InnerProductSpace
open Kpz.ThermalCurrent.ScalarBlock

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {N d m n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}
    {R : Gate α d} {v : Fin N → ℝ} {η : Bond d} {ξ : Bond (d^m)}
    {s : ℕ} {Λ B D k χ β a b E : ℝ} {c : Flows}


variable [NeZero m]

set_option maxHeartbeats 1000000 in
theorem cell_response (Q : RationalSquare V) (hc : Periodic.width c + 1 ≤ m)
    (hv : 0 < V.cT) (g : GibbsLimit (Q.cellEnergy hc) β)
    {C : g.PhysicalCut (cellSpin (V.act v) m)}
    (H : Good V v A R s Λ B) (X : SpinInput η V v A R)
    (hp : 0 < g.susceptibility (cellSpin (V.act v) m))
    (T : Scale (Z (Q.cellEnergy hc) β))
    (hd : Costs (B*m^3) (Q.cellEnergy hc) (cellSpin (V.act v) m) (law (Q.cellEnergy hc) β T)
      (g.susceptibility (cellSpin (V.act v) m))
      (Kpz.ThermalHierarchy.overlap (Q.moment v) G.Cadj c β) D)
    (hΛ : 1 ≤ Λ) (hl : Λ^2 ≤ s) (hk : |k| * (s:ℝ)^2 ≤ 1/Λ^2)
    (hf : Fresh (Q.cellEnergy hc) β (cellGate R m)) (hC : Realizes (cellGate R m) (A.act v) C) :
    let q := cellSpin (V.act v) m
    let χ := g.susceptibility q
    let L := law (Q.cellEnergy hc) β T
    (∀ W, ‖g.equilibrium.packet k W C.b‖ ≤ packetCost B L D χ Λ * s^2) ∧
      Summable (fun j => ⟪g.normalizedCurrent q,g.form.T j C.b⟫_ℂ) ∧
      Nonempty (BlockResponse (Kpz.ThermalHierarchy.overlap (Q.moment v) G.Cadj c β)
        (g.equilibrium.phi (g.normalizedCurrent q) C.b k 0)
        s Λ (L.c⁻¹/χ * (B*m^3)⁻¹) D) := by
  have hs : 1 ≤ (s:ℝ) := (one_le_pow₀ hΛ).trans hl
  have hw : 0 < (Λ*s)^2 := by positivity
  have hk' : |k| * (Λ*s)^2 ≤ 1 := by
    rw [mul_pow,mul_left_comm,mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hΛ))).mp hk
  let Y := ScalarRegister.cell X (Q.cell_basis hc)
  have hsym := Q.current_symmetry hc X.rot v
  have hg := cell_gap H X (Q.cell_basis hc) β _ hd.positive hd.gap
  obtain ⟨hj,hj'⟩ := Y.current hC hf hp hsym T hg hw hd.positive k
  refine ⟨?_,hj,?_⟩
  · intro W
    have he := Y.packet hC hf hp hsym T hg hw hd.positive k W
    unfold packetCost
    rw [add_mul,one_mul]
    exact le_add_of_le_of_nonneg (FamilySize.packet_size _ hs hd.positive hp
      (norm_nonneg _) H.spin he) (sq_nonneg _)
  obtain ⟨a,b,E,hl',hu,he,hsw⟩ := H.pair
  have ht := cell_factor Q hc hv v g hp T k X.rot hsw
  have hb := grouped_const H.bound m
  have hl'' := (one_div_le_one_div_of_le (zero_lt_one.trans_le H.bound) hb)
  rw [one_div,one_div] at hl''
  have he' : Λ^4 * s * (E * m^3) ≤ B * m^3 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  obtain ⟨a',ha,h₀,h₁⟩ := local_estimates hΛ hl hk' hp (phaseCost_nonneg ..)
    (markCost_nonneg ..) (H.bound.trans hb) hd.main (hl''.trans hl') (hu.trans hb) he' ht
  exact ScalarBlock.response hΛ hl hd.positive hk' (Y.through_bound β) hg
    (Y.piece_bound β) (Y.solves β T hg)
    (fun j => cell_defect H X (by positivity) (Y.through_loss β j))
    (fun j n hn => cell_defect H X (by positivity) (Y.piece_loss β j n hn))
    hd.mass hd.tail ha h₀ h₁
    (hj'.trans ((cell_early (rotates_act X.rot v) _ _ hp).trans hd.early))

end Kpz.ThermalFlow

