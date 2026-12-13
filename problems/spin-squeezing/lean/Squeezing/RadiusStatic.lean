module

public import Squeezing.RadiusExchange
public import Squeezing.RadiusSupport
public import Squeezing.GraphEnergyThermalStatic

@[expose] public section

/-!
# From the prepared energy to a bound on the planar order parameter
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open GraphEnergy.Thermal Mixed MixedNoise HybridGibbs

theorem overlap_mass (A : Mat N) (hs : Axis S) (v : Space N) :
    expval (component S (profile A 1)) v = mass (field A S) v := by
  rw [component_profile,pair,eval_sum,mass]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_sum,Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq,expval_rsmul,one_mul,square_form (field_star hs _ _)]
  · intro j _ hj
    rw [Matrix.one_apply_ne hj.symm,expval_rsmul,zero_mul]
  · simp

theorem singlet_bound (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    singletCost (profile A 1) v ≤ 2 * expval (G (profile A B) Δ (N*d)) v := by
  rw [cost_identity (overlap_rows ha),evaluate,overlap_mass A x_axis,
    overlap_mass A y_axis,overlap_mass A z_axis,G_eval]
  have hx := (le_abs_self _).trans (hb.pair_abs (field_star x_axis A) v)
  have hy := (le_abs_self _).trans (hb.pair_abs (field_star y_axis A) v)
  have hz := nonneg_of_mul_nonneg_right ((mass_nn _ _).trans
    (hb.longitudinal (field_star z_axis A) v)) hb.positive
  linarith only [hx,hy,hz,mul_le_mul_of_nonneg_right (overlap_trace ha) (sq_nonneg ‖v‖),
    mul_nonneg (zero_le_one.trans ha.scale) (sq_nonneg ‖v‖)]

theorem charge_bound (ha : Averages A d) (hb : Mixer B Δ K) (hn : 0 < N) (v : Space N) :
    expval ((jz N)^2) v / N ≤ 2*K * expval (G (profile A B) Δ (N*d)) v := by
  apply le_trans _ (z_control ha hb v)
  rw [ChargeTorque.z_square,z_halfSpin,site_sum,← ha.field_sum,sum_apply,
    div_le_iff₀ (by positivity),mul_comm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,mass] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ => (1:ℝ)) (fun i => ‖field A Z i v‖)

theorem initial_G (ha : Averages A d) (hb : Mixer B Δ K) :
    expval (G (profile A B) Δ (N*d)) (plusX N) ≤ 4*K*(N*d) := by
  refine (G_upper ha hb _).trans_eq ?_
  rw [M_eval,plusX_norm,one_pow,mul_one,expval,number_plus,inner_zero_right,Complex.zero_re,
    add_zero]

theorem mean_G (ha : Averages A d) (hb : Mixer B Δ K) {σ : Op N} (hσ : Density σ)
    (he : mean σ (H (profile A B) Δ) ≤ expval (H (profile A B) Δ) (plusX N)) :
    mean σ (G (profile A B) Δ (N*d)) ≤ 4*K*(N*d) := by
  apply le_trans _ (initial_G ha hb)
  rw [G,mean_add,mean_scale,mean_one hσ.trace,form_add,expval_rsmul,eval_one,
    plusX_norm,one_pow]
  exact add_le_add he le_rfl

theorem shortfall_bound (ha : Averages A d) (hb : Mixer B Δ K) (hn : 0 < N)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v : Space N, expval (deficit N) v ≤ C * singletCost (profile A 1) v)
    {σ : Op N} (hσ : Density σ)
    (he : mean σ (H (profile A B) Δ) ≤ expval (H (profile A B) Δ) (plusX N)) :
    shortfall σ ≤ (2*C+2*K) * (4*K*(N*d)) := by
  have hk := hb.positive
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_G ha hb hσ he) (by positivity :
    0 ≤ 2*C+2*K))
  have hu (v : Space N) : expval (deficit N) v + expval ((jz N)^2) v / N ≤
      (2*C+2*K)*expval (G (profile A B) Δ (N*d)) v := by
    linarith only [h v,mul_le_mul_of_nonneg_left (singlet_bound ha hb v) hc,charge_bound ha hb hn v]
  rw [shortfall,hσ.diagonal,hσ.diagonal,hσ.diagonal,Finset.sum_div,
    ←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_assoc,←mul_add,mul_left_comm (2*C+2*K)]
  exact mul_le_mul_of_nonneg_left (hu _) (hσ.p_nonneg _)

theorem static (ha : Averages A d) (hb : Mixer B Δ K) (hn : 0 < N)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v : Space N, expval (deficit N) v ≤ C * singletCost (profile A 1) v)
    {σ : Op N} (hσ : Density σ)
    (he : mean σ (H (profile A B) Δ) ≤ expval (H (profile A B) Δ) (plusX N)) :
    |mean σ (planar N)/(N:ℝ)^2 - 1/4| ≤ 1/(2*N:ℝ) + (2*C+2*K) * (4*K*d) ∧
    mean σ ((jz N)^2)/(N:ℝ)^2 ≤ (2*C+2*K) * (4*K*d) := by
  have hN : 0 < (N:ℝ) := by positivity
  have hy : shortfall σ / N ≤ (2*C+2*K) * (4*K*d) := by
    rw [div_le_iff₀ hN]
    exact (shortfall_bound ha hb hn hc h hσ he).trans_eq (by ring)
  have hx : mean σ (planar N)/(N:ℝ)^2 - 1/4 = 1/(2*N:ℝ) - shortfall σ / N := by
    field_simp
    linarith only [hσ.identity hn]
  refine ⟨?_,le_trans ?_ hy⟩
  · rw [hx]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/(2*N:ℝ)),abs_of_nonneg
      (div_nonneg (hσ.shortfall_nonneg hn) hN.le)]
    exact add_le_add le_rfl hy
  · rw [shortfall,add_div,div_div,←sq]
    exact le_add_of_nonneg_left (div_nonneg (hσ.deficit_nonneg hn) hN.le)

end Squeezing.Radius
