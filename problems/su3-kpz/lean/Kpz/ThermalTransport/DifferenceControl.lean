import Kpz.ThermalTransport.DifferenceBound
import Kpz.ThermalTransport.DifferenceExpansion
import Kpz.ThermalCurrent.VertexControl

/-!
# Bounds for traced mixed differences of the iterated sweep

An inverse-time reserve works both for the contracting part and for
the remainder with an unrestricted prefix. It costs a polynomial in
the depth and the number of sweeps.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Difference

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n J k : ℕ} {R : Gate α d} {Q : Fin N → Obs d n}
    {B S U : Finset (Fin n)} {M μ θ b : ℝ}

def reserveAt (θ : ℝ) (k : ℕ) := (1-θ)/(2*((k:ℝ)+1))

def rate (θ : ℝ) := θ+(1-θ)/2

def weight (θ μ : ℝ) (J k : ℕ) := 8*((J:ℝ)+1)*((k:ℝ)+1)*μ/(1-θ)

theorem weight_nonneg (hθ' : θ < 1) (hμ : 0 ≤ μ) (J k : ℕ) : 0 ≤ weight θ μ J k :=
  div_nonneg (by positivity) (sub_nonneg.mpr hθ'.le)

theorem rate_lt (hθ' : θ < 1) : rate θ < 1 := by unfold rate; linarith

theorem reserveAt_bound (hθ : 0 ≤ θ) (hθ' : θ < 1) (k : ℕ) :
    0 ≤ reserveAt θ k ∧ reserveAt θ k ≤ (1-θ)/2 ∧ (k:ℝ) * reserveAt θ k ≤ 1 := by
  unfold reserveAt
  have h := sub_pos.mpr hθ'
  refine ⟨by positivity,div_le_div_of_nonneg_left h.le (by norm_num) (by linarith),?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem power_reserve (hθ : 0 ≤ θ) (hθ' : θ < 1) (k : ℕ) :
    (1+reserveAt θ k)^k ≤ exp 1 := by
  obtain ⟨ha,hb,hc⟩ := reserveAt_bound hθ hθ' k
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1+reserveAt θ k)
    (by linarith [add_one_le_exp (reserveAt θ k)] : 1+reserveAt θ k ≤ exp (reserveAt θ k)) k).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  exact hc

theorem initial (R : Gate α d) (B : Finset (Fin n)) (hQ : ‖Q‖ ≤ M) (hb : 0 ≤ b)
    (S U : Finset (Fin n)) (hU : U ⊆ S) :
    envelope R Q B S U 0 ≤ M*b^(S.card+U.card) := by
  rcases S.eq_empty_or_nonempty with rfl|hS
  · have hu : U = ∅ := subset_empty.mp hU
    simpa only [envelope,hu,card_empty,add_zero,pow_zero,mul_one,mixed_empty,traceSites_empty,
      power,Function.iterate_zero_apply] using hQ
  have hM := (norm_nonneg _).trans hQ
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M*b^(S.card+U.card))).mpr
  intro a
  change ‖traceSites U (mixed B S (fun _ => Q a))‖ ≤ _
  rw [mixed_const _ _ hS,map_zero,norm_zero]
  positivity

theorem envelope_estimate {γ : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M) (hS : S.card ≤ J+1) (hU : U ⊆ S)
    (hf : ∀ T ⊆ S, ∀ W ⊆ T, ∀ j, envelope R Q B T W (j+1) ≤
      diffStep γ μ (envelope R Q B) T W j) (k : ℕ) :
    envelope R Q B S U k ≤ M*(γ+reserveAt θ k)^k*weight θ μ J k^(S.card+U.card) := by
  let x := reserveAt θ k / (4*((J:ℝ)+1))
  obtain ⟨ha,hb,hc⟩ := reserveAt_bound hθ hθ' k
  have hd : reserveAt θ k ≤ 1 := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hh : 4*S.card*x ≤ reserveAt θ k := by
    unfold x
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (reserveAt _ _)]
    have he : (S.card:ℝ) ≤ (J:ℝ)+1 := by exact_mod_cast hS
    gcongr
  have hμ' : μ ≤ weight θ μ J k*x := by
    have hp := sub_pos.mpr hθ'
    unfold weight x reserveAt
    apply le_of_eq
    field_simp
    ring
  have hw := weight_nonneg hθ' hμ J k
  exact iterate hU hx hx' ha hd hh hγ hμ hμ' hw ((norm_nonneg _).trans hQ)
    (fun T _ W hW => initial R B hQ hw T W hW) (fun T ht W hW j _ => hf T ht W hW j)

theorem near_difference (hc : Control R Q B J θ μ)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hd : Disjoint B S) (hS : S.card ≤ J+1) (hU : U ⊆ S) (k : ℕ) (a : Fin N) :
    ‖traceSites U (mixed B S (power R (Q a) k))‖ ≤
      M*(rate θ)^k*weight θ μ J k^(S.card+U.card) := by
  have h := envelope_estimate (B := B) (R := R) hθ hθ hθ' hμ hQ hS hU
    (fun T ht => hc.near T (hd.mono_right ht) ((card_le_card ht).trans hS)) k
  obtain ⟨ha,hb,_⟩ := reserveAt_bound hθ hθ' k
  have hw := weight_nonneg hθ' hμ J k
  have hM := (norm_nonneg _).trans hQ
  refine ((norm_le_pi_norm (fun b => traceSites U (mixed B S (power R (Q b) k))) a).trans h).trans ?_
  unfold rate
  gcongr

theorem far_difference (hc : Control R Q B J θ μ)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M) {i : Fin n}
    (hd : Disjoint (B ∪ Iio i) S) (hS : S.card ≤ J+1) (hU : U ⊆ S) (k : ℕ) (a : Fin N) :
    ‖traceSites U (mixed (B ∪ Iio i) S (power R (Q a) k))‖ ≤
      M*exp 1*weight θ μ J k^(S.card+U.card) := by
  have h := envelope_estimate (B := B ∪ Iio i) (R := R) zero_le_one hθ hθ' hμ hQ hS hU
    (fun T ht => hc.far i T (hd.mono_right ht) ((card_le_card ht).trans hS)) k
  exact ((norm_le_pi_norm (fun b => traceSites U (mixed (B ∪ Iio i) S (power R (Q b) k))) a).trans h).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (power_reserve hθ hθ' k)
      ((norm_nonneg _).trans hQ)) (pow_nonneg (weight_nonneg hθ' hμ _ _) _))

end Kpz.ThermalTransport.Difference
