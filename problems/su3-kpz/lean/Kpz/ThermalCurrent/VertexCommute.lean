import Kpz.ThermalCurrent.VertexScaled

/-!
# Cancellation of an averaged physical commutator

Invariance under the total spin allows the physical end of a vertex
to move cyclically through the partial expectation. The remaining
commutator acts only on the new register.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {c : ℂ} {H : Fin N → Matrix α α ℂ} {Z : Fin n → Joint α d n}
    {ε : ℝ} {P : Obs d n} {X : Joint α d n}

theorem contract_cycle {D : Obs d n} (hc : Commute P D) (M : Joint α d n) :
    contract P (siteHom α _ D * M) = contract P (M * siteHom α _ D) := by
  rw [contract_eq, contract_eq, ← Matrix.mul_assoc, ← map_mul, hc.eq, map_mul,
    Matrix.mul_assoc, siteHom_apply D, trR_one_kron_comm, Matrix.mul_assoc]

theorem contract_tensor_ad {D : Obs d n} (hc : Commute P D) (M : Joint α d n)
    (B : Matrix α α ℂ) :
    contract P (adM M (auxHom α _ B * siteHom α _ D)) =
      contract P (adM M (auxHom α _ B) * siteHom α _ D) := by
  rw [ad_apply,ad_apply,Matrix.sub_mul,map_sub,map_sub,
    ← Matrix.mul_assoc M,aux_site_comm B D,Matrix.mul_assoc (siteHom α _ D),contract_cycle hc]

theorem LinearGate.contract_total (h : LinearGate V H c Z)
    (hs : Block.SpinInvariant V P) (M : Joint α d n) :
    contract P (adM M (∑ i, Z i)) =
      ∑ a, contract P (adM M (auxHom α _ (H a)) * siteHom α _ (Block.sumSpin (V.T a) n)) := by
  unfold LinearGate at h
  simp only [h, Finset.sum_add_distrib, map_add, map_sum, map_smul,ad_eq_zero
    (show M * 1 = 1 * M by simp), smul_zero, Finset.sum_const_zero,add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← contract_tensor_ad (hs a)]
  simp only [Block.sumSpin,map_sum,Finset.mul_sum]

variable [NeZero d] [Nonempty α]

theorem LinearGate.expectation_ad (h : LinearGate V H c Z)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : Block.SpinInvariant V P)
    (hz : ∀ i, Valid (Z i)) (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (hx : ∀ a, Commute X (auxHom α _ (H a))) (u : ℝ) :
    ‖contract P (adM (path Z univ u X) (∑ i, Z i))‖ ≤
      (2 * ‖X‖ * (n * (ε * cost V))) * (cost V * n) := by
  rw [h.contract_total hs]
  unfold cost
  rw [Finset.sum_mul, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun a _ => (contract_norm hp hn _).trans ?_
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · rw [ad_skew,norm_neg]
    simpa only [cost,Finset.card_univ,Fintype.card_fin] using
      path_comm u hz (h.aux_bound hc a) (hx a) univ
  · exact (norm_siteHom _ _).trans (Block.norm_loc_sum _ _)
  · have hs := cost_nonneg V
    unfold cost at hs
    positivity

theorem LinearGate.expectation (h : LinearGate V H c Z)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : Block.SpinInvariant V P)
    (hz : ∀ i, Valid (Z i)) (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (hx : ∀ a, Commute X (auxHom α _ (H a))) :
    ‖contract P (path Z univ (Real.pi/2) X) - contract P X‖ ≤
      (3 * Real.pi / 2 * (cost V)^2 * (n:ℝ)^2 * ε) * ‖X‖ := by
  have hd := cost_nonneg V
  refine (variation hz (show 0 ≤ ε * cost V * cost V by positivity)
    (h.gate_bound hc) ((contract P).restrictScalars ℝ) (contract_norm hp hn)
    (h.expectation_ad hp hn hs hz hε hc hx)).trans_eq ?_
  ring

end Turn
end Kpz.ThermalCurrent
