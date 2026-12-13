module

public import Squeezing.RadiusSandwich

@[expose] public section

/-!
# Quadratic growth of the excitation number from the conserved energy
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {a s : ℝ}

/-- A free positive weight trades excitation against longitudinal energy. -/
theorem young {x g m r : ℝ} (hg : 0 ≤ g) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hx : x^2 ≤ r*g*m) (a : ℝ) :
    2*a*|x| ≤ a^2*g + r*m := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (2*a)),
    sq_nonneg (a^2*g-r*m)]

def rate (K : ℝ) := (4*K^2)^2

theorem rate_lo (hb : Mixer B Δ K) : 4 ≤ rate K := by
  rw [rate]
  have hk := hb.one
  nlinarith only [hk,sq_nonneg (K-1),sq_nonneg (4*K^2-4)]

theorem weighted_T (ha : Averages A d) (hb : Mixer B Δ K) (hc : 0 ≤ a) (v : Space N) :
    2*a*|weighted (N*d) (T (profile A B) Δ) v| ≤
      a^2 * weighted (N*d) (G (profile A B) Δ (N*d)) v +
      rate K * ‖M N (N*d) v‖^2 := by
  have hf := zero_le_one.trans ha.scale
  have he (u : Space N) := young (G_nn ha hb u) (M_nn hf u) (sq_nonneg _)
    (T_bound ha hb u) a
  have h0 := mul_le_mul_of_nonneg_left (he v) hf
  have h1 := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he (count (1:Mat N) i v)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h1
  rw [←weighted_M,weighted,weighted,weighted,average,average,average,rate]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 2*a)).trans ?_
  rw [abs_mul,abs_of_nonneg hf]
  have h2 := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs
    (fun i => expval (T (profile A B) Δ) (count (1:Mat N) i v)) Finset.univ)
    (show 0 ≤ 2*a by positivity)
  linarith only [h0,h1,h2]

def speed (W : Mat N) (Δ F K : ℝ) (v : Space N) :=
  ‖G W Δ F v‖ + 2*K*‖v‖

theorem speed_nonneg (W : Mat N) (Δ F : ℝ) (hk : 0 ≤ K) (v : Space N) :
    0 ≤ speed W Δ F K v := by unfold speed; positivity

theorem torque_square (W : Mat N) (Δ F : ℝ) :
    torque (H W Δ) (M N F * M N F) =
      M N F * T W Δ + T W Δ * M N F := by
  have ht : Complex.I • ad (H W Δ) (M N F) = T W Δ := by
    rw [M,map_add,map_smul,ad_eq _ 1,mul_one,one_mul,sub_self,Sharp.op_scale_zero,zero_add]
    rfl
  change Complex.I • ad (H W Δ) _ = _
  rw [ad_mul,←ht,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar]
  module

theorem torque_weighted (ha : Averages A d) (hb : Mixer B Δ K)
    (hc : 0 ≤ a) (v : Space N) :
    a * |expval (torque (H (profile A B) Δ) (M N (N*d) * M N (N*d))) v| ≤
      a^2 * ‖M N (N*d) v‖ * speed (profile A B) Δ (N*d) K v +
      rate K * ‖M N (N*d) v‖^2 + a * 8*K*‖v‖*‖M N (N*d) v‖ := by
  rw [torque_square,weighted_identity,speed]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hc).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := weighted_T ha hb hc v
  have h2 := mul_le_mul_of_nonneg_left (weighted_G ha hb v) (sq_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left (double_T ha hb ha.id v) hc
  have h4 := mul_le_mul_of_nonneg_left (eval_le_norm (M N (N*d)) v)
    (mul_nonneg hc hb.positive.le)
  linarith only [h1,h2,h3,h4]

theorem moment_bound (ha : Averages A d) (hb : Mixer B Δ K)
    (hc : 1 ≤ a) (v : Space N) :
    a * |expval (torque (H (profile A B) Δ) (M N (N*d) * M N (N*d))) v| ≤
      2*‖M N (N*d) v‖ * (‖M N (N*d) v‖ +
        rate K * speed (profile A B) Δ (N*d) K v * a^2) := by
  have hr := rate_lo hb
  have hr' : 0 < rate K := by linarith only [hr]
  have hk := hb.positive
  have hc' := zero_le_one.trans hc
  have hd : 8*K*‖v‖ ≤ rate K * speed (profile A B) Δ (N*d) K v := by
    rw [speed]
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ K * ‖v‖ by positivity),
      mul_nonneg hr'.le (norm_nonneg (G (profile A B) Δ (N*d) v))]
  have he := mul_le_mul hd (show a ≤ a^2 by nlinarith only [hc]) hc'
    (mul_nonneg hr'.le (speed_nonneg _ _ _ hk.le _))
  apply le_of_mul_le_mul_left _ hr'
  linarith only [torque_weighted ha hb (mul_nonneg hr'.le hc') v,
    mul_le_mul_of_nonneg_right he (mul_nonneg hr'.le (norm_nonneg (M N (N*d) v))),
    mul_nonneg hr'.le (sq_nonneg ‖M N (N*d) v‖)]

end Squeezing.Radius
