import Kpz.ThermalCurrent.VertexFlowVariation
import Kpz.ThermalCurrent.VertexFlowLift
import Kpz.ThermalCurrent.VertexStack

/-!
# Approximate invariance under exponential sweeps

Suppose the generator is linear in the spin generators and has almost
commuting auxiliary coefficients. In the physical expectation the
total spin term vanishes. The remaining derivative only sees the
small commutators of the coefficients among themselves.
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

variable [NeZero d] [Nonempty α]
    {H : Fin N → Matrix α α ℂ} {c : ℂ} {Z : Fin n → Joint α d n}
    {G' : Fin n → Joint α d n} {P : Obs d n} {X : Joint α d n} {ε δ : ℝ} {z : ℂ}

omit [Nonempty α] in
theorem LinearGate.flow_aux (h : LinearGate V H c Z)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (a : Fin N) :
    ‖adM (auxHom α _ (H a)) (∑ i, Z i)‖ ≤ n * (ε * cost V) := by
  rw [map_sum]
  have he : (n:ℝ) * (ε * cost V) = ∑ _ : Fin n, ε * cost V := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [he]
  exact norm_sum_le_of_le _ fun i _ => h.aux_bound hc a i

theorem LinearGate.flow_expectation_ad (h : LinearGate V H c Z)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : Block.SpinInvariant V P)
    (hz : ∀ i, (Z i)ᴴ = -Z i) (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (hx : ∀ a, Commute X (auxHom α _ (H a))) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖contract P (adM ((flow (∑ i, Z i) t)ᴴ * X * flow (∑ i, Z i) t) (∑ i, Z i))‖ ≤
      (2 * ‖X‖ * (n * (ε * cost V))) * (cost V * n) := by
  rw [h.contract_total hs]
  unfold cost
  rw [Finset.sum_mul, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun a _ => (contract_norm hp hn _).trans ?_
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · rw [ad_skew,norm_neg]
    exact (flow_acted_comm (skew_sum hz univ) (hx a) ht).trans
      (mul_le_mul_of_nonneg_left (h.flow_aux hc a) (by positivity))
  · exact (norm_siteHom _ _).trans (Block.norm_loc_sum _ _)
  · have hh := cost_nonneg V
    unfold cost at hh
    positivity

theorem LinearGate.flow_mean (h : LinearGate V H c Z)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : Block.SpinInvariant V P)
    (hz : ∀ i, (Z i)ᴴ = -Z i) (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (hx : ∀ a, Commute X (auxHom α _ (H a))) :
    ‖contract P ((flow (∑ i, Z i) 1)ᴴ * X * flow (∑ i, Z i) 1) - contract P X‖ ≤
      (2 * (cost V)^2 * (n:ℝ)^2 * ε) * ‖X‖ := by
  refine (flow_variation (skew_sum hz univ) ((contract P).restrictScalars ℝ) (contract_norm hp hn)
    (h.flow_expectation_ad hp hn hs hz hε hc hx)).trans_eq ?_
  ring

def meanLoss (V : Rep G (Fin d)) (n : ℕ) (δ ε : ℝ) :=
  2 * n * δ + 4 * (cost V)^2 * (n:ℝ)^2 * ε

omit [NeZero d] in
theorem meanLoss_nonneg (V : Rep G (Fin d)) (n : ℕ) (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    0 ≤ meanLoss V n δ ε := by unfold meanLoss; positivity

theorem LinearGate.path_mean (h : LinearGate V H c Z)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : Block.SpinInvariant V P)
    (hg : ∀ i, Valid (G' i)) (hz : ∀ i, (Z i)ᴴ = -Z i) (hu : ‖z‖ = 1)
    (hd : ∀ i, ‖G' i - z • flow (Z i) 1‖ ≤ δ)
    (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (hx : ∀ a, Commute X (auxHom α _ (H a))) :
    ‖contract P (path G' univ (Real.pi/2) X) - contract P X‖ ≤
      meanLoss V n δ ε * ‖X‖ := by
  have hv := cost_nonneg V
  have he := path_flow hg hz hu hd (show 0 ≤ ε * cost V * cost V by positivity)
    (h.gate_bound hc) univ X
  rw [card_univ,Fintype.card_fin] at he
  have hb := (contract_norm hp hn _).trans he
  rw [map_sub] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb (h.flow_mean hp hn hs hz hε hc hx)).trans_eq ?_)
  unfold meanLoss
  ring

end Turn
end Kpz.ThermalCurrent
