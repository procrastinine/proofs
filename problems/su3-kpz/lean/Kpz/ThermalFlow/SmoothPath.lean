import Kpz.ThermalCurrent.VertexFlowAverage

/-!
# Near-invariance for observables that depend on the incoming spin

The commutator with an auxiliary spin can be transported through a
unitary flow. Besides the cost of commuting two generators, the resulting
bound contains the commutator of the spin with the input observable.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn

theorem ad_product (B U X : Mat α) :
    ‖adM B (U * X)‖ ≤ ‖adM B U‖ * ‖X‖ + ‖U‖ * ‖adM B X‖ := by
  rw [ad_mul]
  exact (norm_add_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))

theorem ad_sandwich {B U W : Mat α} {R : ℝ} (hU : ‖U‖ = 1) (hW : ‖W‖ = 1)
    (h : ‖adM B U‖ ≤ R) (h' : ‖adM B W‖ ≤ R) (X : Mat α) :
    ‖adM B (U * X * W)‖ ≤ 2 * ‖X‖ * R + ‖adM B X‖ := by
  refine (ad_product ..).trans ?_
  rw [hW,mul_one]
  refine (add_le_add ((ad_product B U X).trans
    (add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _)) le_rfl))
    (mul_le_mul (norm_mul_le ..) h' (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [hU]
  ring

lemma ad_flow [Nonempty α] {Z : Mat α} (hz : Zᴴ = -Z) (B X : Mat α)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖adM B ((flow Z t)ᴴ * X * flow Z t)‖ ≤ 2 * ‖X‖ * ‖adM B Z‖ + ‖adM B X‖ := by
  have h (u : ℝ) (hu : |u| ≤ 1) : ‖adM B (flow Z u)‖ ≤ ‖adM B Z‖ :=
    (flow_comm hz B u).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hv : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  rw [flow_star hz]
  exact ad_sandwich (norm_unitary (flow_unitary hz (-t))) (norm_unitary (flow_unitary hz t))
    (h (-t) (by rwa [abs_neg])) (h t hv) X

variable [NeZero d] [Nonempty α]
    {H : Fin N → Mat α} {c z : ℂ} {Z G' : Fin n → Joint α d n}
    {P : Obs d n} {δ ε M : ℝ} {X : Joint α d n}

lemma smooth_flow (h : LinearGate V H c Z)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : SpinInvariant V P)
    (hz : ∀ i, (Z i)ᴴ = -Z i) (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (hM : 0 ≤ M) (hx : ∀ a, ‖adM (auxHom α _ (H a)) X‖ ≤ M) :
    ‖contract P ((flow (∑ i, Z i) 1)ᴴ * X * flow (∑ i, Z i) 1) - contract P X‖ ≤
      (2 * ‖X‖ * (n * (ε * Turn.cost V)) + M) * (Turn.cost V * n) := by
  refine flow_variation (skew_sum hz univ) ((contract P).restrictScalars ℝ)
    (contract_norm hp hn) ?_
  intro t ht
  change ‖contract P (adM _ _)‖ ≤ _
  rw [h.contract_total hs]
  unfold Turn.cost
  rw [Finset.sum_mul,Finset.mul_sum]
  refine norm_sum_le_of_le _ fun a _ => (contract_norm hp hn _).trans ?_
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · rw [ad_skew,norm_neg]
    exact (ad_flow (skew_sum hz univ) _ X ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left (h.flow_aux hc a) (by positivity)) (hx a))
  · exact (norm_siteHom _ _).trans (Block.norm_loc_sum _ _)
  · have hh := Turn.cost_nonneg V
    unfold Turn.cost at hh
    positivity

theorem smooth_path (h : LinearGate V H c Z)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : SpinInvariant V P)
    (hg : ∀ i, Turn.Valid (G' i)) (hz : ∀ i, (Z i)ᴴ = -Z i) (hu : ‖z‖ = 1)
    (hd : ∀ i, ‖G' i - z • flow (Z i) 1‖ ≤ δ)
    (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε)
    (hM : 0 ≤ M) (hx : ∀ a, ‖adM (auxHom α _ (H a)) X‖ ≤ M) :
    ‖contract P (path G' univ (Real.pi/2) X) - contract P X‖ ≤
      meanLoss V n δ ε * ‖X‖ + Turn.cost V * n * M := by
  have hv := Turn.cost_nonneg V
  have he := path_flow hg hz hu hd (show 0 ≤ ε * Turn.cost V * Turn.cost V by positivity)
    (h.gate_bound hc) univ X
  rw [card_univ,Fintype.card_fin] at he
  have hb := (contract_norm hp hn _).trans he
  rw [map_sub] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb (smooth_flow h hp hn hs hz hε hc hM hx)).trans_eq ?_)
  unfold meanLoss
  ring

end Kpz.ThermalFlow
