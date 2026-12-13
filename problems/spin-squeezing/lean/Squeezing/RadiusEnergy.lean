module

public import Squeezing.RadiusMix

@[expose] public section

/-!
# A positive energy controlling the longitudinal spin fields
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

def H (W : Mat N) (Δ : ℝ) : Op N := GraphDynamics.xxz 0 1 Δ W

def G (W : Mat N) (Δ F : ℝ) : Op N :=
  H W Δ + (((N:ℝ)/8 + 2*F:ℝ):ℂ) • 1

def T (W : Mat N) (Δ : ℝ) : Op N := torque (H W Δ) (number N)

theorem H_eq (A B : Mat N) (Δ : ℝ) :
    H (profile A B) Δ =
    -(((1/2:ℝ):ℂ) • (pair B (field A X) (field A X) +
      pair B (field A Y) (field A Y) + (Δ:ℂ) • pair B (field A Z) (field A Z))) := by
  rw [H,GraphDynamics.xxz,V,one_smul,component_scale,component_profile,
    component_profile,component_profile,zero_sub]

theorem H_symm (W : Mat N) (Δ : ℝ) : (H W Δ).toLinearMap.IsSymmetric := by
  rw [H,GraphDynamics.xxz,zero_sub]
  rw [← scale_neg,← Complex.ofReal_neg]
  exact (V_symmetric _ _ _).smul (Complex.conj_ofReal _)

theorem G_symm (W : Mat N) (Δ F : ℝ) : (G W Δ F).toLinearMap.IsSymmetric := by
  apply (H_symm W Δ).add
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (_ • (1:Op N)) = _
  rw [star_smul _ (1:Op N),star_one,Complex.star_def,Complex.conj_ofReal]

theorem G_commute (W : Mat N) (Δ F : ℝ) : Commute (G W Δ F) (H W Δ) :=
  (Commute.refl _).add_left (commute_scale (Commute.one_right _) _).symm

theorem G_eval (A B : Mat N) (Δ F : ℝ) (v : Space N) :
    expval (G (profile A B) Δ F) v =
      (N/8 + 2*F) * ‖v‖^2 - (expval (pair B (field A X) (field A X)) v +
      expval (pair B (field A Y) (field A Y)) v +
      Δ * expval (pair B (field A Z) (field A Z)) v) / 2 := by
  rw [G,H_eq,form_add,eval_neg,expval_rsmul,form_add,form_add,
    expval_rsmul,expval_rsmul,eval_one]
  ring

theorem G_lower (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    mass (field A Z) v ≤
      2 * K * (expval (G (profile A B) Δ (N*d)) v - N*d*‖v‖^2) := by
  have hx := (le_abs_self _).trans (hb.pair_abs (field_star x_axis A) v)
  have hy := (le_abs_self _).trans (hb.pair_abs (field_star y_axis A) v)
  rw [ha.x_mass] at hx
  have hs := ha.cap_sum v
  rw [M_eval] at hs
  rw [G_eval]
  refine (hb.longitudinal (field_star z_axis A) v).trans ?_
  rw [mul_assoc, mul_left_comm]
  have hn := mul_nonneg (zero_le_one.trans ha.scale) (sq_nonneg ‖v‖)
  exact mul_le_mul_of_nonneg_left (by linarith only [hx,hy,hs,hn]) hb.positive.le

theorem G_lo (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    N*d * ‖v‖^2 ≤ expval (G (profile A B) Δ (N*d)) v := by
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mass_nn _ _).trans (G_lower ha hb v)) (mul_pos (by norm_num) hb.positive))

theorem G_nn (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    0 ≤ expval (G (profile A B) Δ (N*d)) v :=
  (mul_nonneg (zero_le_one.trans ha.scale) (sq_nonneg _)).trans (G_lo ha hb v)

theorem z_control (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    mass (field A Z) v ≤ 2*K * expval (G (profile A B) Δ (N*d)) v :=
  (G_lower ha hb v).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (zero_le_one.trans ha.scale) (sq_nonneg _)))
    (mul_nonneg (by norm_num) hb.positive.le))

theorem G_upper (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    expval (G (profile A B) Δ (N*d)) v ≤ 4*K * expval (M N (N*d)) v := by
  have hx := (neg_le_abs _).trans (hb.pair_abs (count_star A) v)
  have hy := (neg_le_abs _).trans (hb.pair_abs (field_star y_axis A) v)
  have hz := mul_le_mul hb.anisotropy (hb.pair_abs (field_star z_axis A) v)
    (abs_nonneg _) hb.positive.le
  rw [← abs_mul] at hz
  have hn := mul_nonneg (zero_le_one.trans ha.scale) (sq_nonneg ‖v‖)
  have hv := M_nn (zero_le_one.trans ha.scale) v
  have hm := mul_le_mul_of_nonneg_right hb.one hv
  have h1 := mul_le_mul_of_nonneg_left (ha.cap_field (Or.inr rfl) v) hb.positive.le
  have h2 := ha.cap_sum v
  rw [G_eval,x_pair ha hb,form_add,eval_sub,expval_rsmul,eval_one]
  rw [M_eval] at hv hm h1 h2 ⊢
  linarith only [hx,hy,(neg_le_abs _).trans hz,hn,hm,h1,h2,number_nn v,
    mass_nn (field A Z) v]

theorem T_eq (A B : Mat N) (Δ : ℝ) :
    T (profile A B) Δ = (((1-Δ)/2:ℝ):ℂ) •
      (pair B (field A Y) (field A Z) + pair B (field A Z) (field A Y)) := by
  have h : T (profile A B) Δ = - torque (H (profile A B) Δ) (jx N) := by
    rw [T,number_eq]
    change Complex.I • ad (H (profile A B) Δ) (_ - jx N) =
      -(Complex.I • ad (H (profile A B) Δ) (jx N))
    rw [map_sub,map_smul,ad_eq _ 1,mul_one,one_mul]
    module
  rw [h,H,Sharp.torque_x,Sharp.cross,bilinear_profile,bilinear_profile]
  push_cast
  module

theorem T_bound (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) :
    expval (T (profile A B) Δ) v ^ 2 ≤
      (4*K^2)^2 * expval (G (profile A B) Δ (N*d)) v * expval (M N (N*d)) v := by
  have h1 := hb.pair_sq (field_star y_axis A) (field A Z) v
  have h2 := hb.pair_sq (field_star z_axis A) (field A Y) v
  rw [T_eq,expval_rsmul,form_add,mul_pow]
  have hk := hb.positive
  have hv := G_nn ha hb v
  have hm := M_nn (zero_le_one.trans ha.scale) v
  have hc : 0 ≤ (1-Δ)/2 := by linarith only [hb.easy]
  have hc' : (1-Δ)/2 ≤ K := by linarith only [hb.one,(neg_le_abs _).trans hb.anisotropy]
  refine le_trans (b:=K^2 * (4 * mass (field A Z) v * mass (field A Y) v)) ?_ ?_
  · refine mul_le_mul (pow_le_pow_left₀ hc hc' 2) ?_ (sq_nonneg _) (sq_nonneg _)
    exact add_sq_le.trans (by linarith only [h1,h2])
  refine le_trans (b:=K^2 * (4 * (2*K * expval (G (profile A B) Δ (N*d)) v) *
      expval (M N (N*d)) v)) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (z_control ha hb v) (by norm_num))
      (ha.cap_field (Or.inl rfl) v) (mass_nn _ _) (by positivity)) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right hb.one
    (show 0 ≤ K^3 * expval (G (profile A B) Δ (N*d)) v * expval (M N (N*d)) v
      by positivity)
  linarith only [h3,
    show 0 ≤ K^3 * expval (G (profile A B) Δ (N*d)) v * expval (M N (N*d)) v by positivity]

end Squeezing.Radius
