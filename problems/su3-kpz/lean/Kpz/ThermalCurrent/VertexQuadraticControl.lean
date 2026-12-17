import Kpz.ThermalRegister.TraceCell
import Kpz.ThermalCurrent.VertexQuadraticCellBound
import Kpz.ThermalCells.EndpointBound

/-!
# The two small quantities for a quadratic gate

A commutator of register entries and a positive derivative of the
gate are both of order 1/s. Blocking a fixed number of sites
preserves both bounds, including for a linear combination of the
higher charges.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalCurrent.Quadratic

open Kpz.ThermalRegister.Response Kpz.ThermalRegister.Response.ResponsePair
open Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement Kpz.ThermalHierarchy

variable {N d m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ} [NeZero d]

theorem gate_control (hv : 0 < V.cT) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u →
          EntryControl (P.gate u) (C/s) := by
  obtain ⟨A,hA,hg⟩ := expansions hv hh
  refine ⟨(2*A)^2,sq_nonneg _,?_⟩
  intro α _ _ _ s P hs u hu i j k l
  have hx := hg P hs u hu
  have he := hx.inverse_pair ((i,j),(k,l))
  rw [comm_shift] at he
  have hu' : 0 < u := lt_of_lt_of_le (by exact_mod_cast hs) hu
  have ht : 0 ≤ (s:ℝ)/u := by positivity
  have hp := zero_le_one.trans hA
  have hb := mul_le_of_le_one_right (show 0 ≤ 2*A by positivity) hx.size
  refine he.trans ?_
  have he' : 0 ≤ (s:ℝ)⁻¹ := by positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb he') hb (by positivity)
    (by positivity)).trans_eq (by ring)

variable [NeZero m]

theorem cell_control (hv : 0 < V.cT) (hh : 0 < h) (Q : RationalSquare V)
    {c : Flows} (hc : Periodic.width c ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u →
        EntryControl (cellGate (P.gate u) m) (C/s) ∧
        ‖endpointTangent Q (P.gate u) (fun z => (P.gate (u-z)).R) m c‖ ≤ C/s := by
  obtain ⟨A,hA,hg⟩ := gate_control hv hh
  obtain ⟨_,B,_,hB,hj⟩ := Scaling.regular_gate_jets hv hh m
  let C := (m:ℝ) * (m * FreshGate.loss (Fin d × Fin d) A)
  let D := chargeCost Q m c * (2^m * (1+B) * B)
  have h₀ := chargeCost_nonneg (Q:=Q) (m:=m) c
  have hd : 0 ≤ D := by unfold D; positivity
  have hc₀ : 0 ≤ C := by unfold C FreshGate.loss; positivity
  refine ⟨C + D + 1,by positivity,?_⟩
  intro α _ _ _ s P hs u hu
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hu' := zero_lt_one.trans_le (hs'.trans hu)
  constructor
  · apply ((hg P hs u hu).cell m).mono
    have e : (m:ℝ) * (m * FreshGate.loss (Fin d × Fin d) (A/s)) = C/s := by
      unfold C FreshGate.loss
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · let K := fun z => (P.gate (u-z)).R
    have hk : BoundedJets m (deriv K) (B/s) := by
      intro i hi
      rw [jet_deriv]
      refine ((hj P hs u hu).2 i hi).norm.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hB.le ?_) (Nat.cast_nonneg _))
      exact pow_le_one₀ (by positivity) ((div_le_one hu').mpr hu)
    have H := P.intertwines Q u
    refine (H.tangent_bound hc (BoundedJets.source_bound H.smooth (H.unitary 0) hs' hk)).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (show D ≤ C + D + 1 by linarith) (Nat.cast_nonneg _)

end Kpz.ThermalCurrent.Quadratic
