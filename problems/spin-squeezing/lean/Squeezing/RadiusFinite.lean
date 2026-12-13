module

public import Squeezing.RadiusTorque
public import Squeezing.DiffusePolarized

@[expose] public section

/-!
# Finite-size comparison with the ordinary sheared-spin detector
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open DiffuseSpin Mixed MixedNoise Velocity

def window (N : ℕ) (d t : ℝ) := (N:ℝ) * d^2 * (1+|t|)^3
def errorBound (N : ℕ) (d K t : ℝ) := 32*K^2*growth K * window N d t

theorem H_charge (W : Mat N) (Δ : ℝ) : Commute (H W Δ) (jz N) := by
  rw [H,ferro_system]
  exact system_charge (iso_rot _ _) _

theorem H_reflection (W : Mat N) (Δ : ℝ) (v : Space N) :
    Parity.allX N (H W Δ v) = H W Δ (Parity.allX N v) := by
  rw [H,ferro_system]
  exact system_reflection (iso_rot _ _) _ _

theorem prepared_pure (L : Op N) :
    Ward.prepared (state N 1 0) L = ‖L (plusX N)‖ := by
  rw [Ward.prepared,←GraphCost.initial,mean,projector_trace,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    show (⟪L (plusX N),L (plusX N)⟫_ℂ).re = ‖L (plusX N)‖^2 from
      (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm,Real.sqrt_sq (norm_nonneg _)]

theorem integrate_bound {t c : ℝ}
    (hb : ∀ s ∈ Set.uIcc 0 t,
      ‖translate (H W Δ) (residual W Δ) s (plusX N)‖ ≤ c) :
    ‖slip (H W Δ) 1 (1-Δ) t (plusX N)‖ ≤ c * |t| := by
  have he (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      ProductEnergy.rms (state N 1 0) (translate (H W Δ) (slopeError (H W Δ) 1 (1-Δ)) s) ≤
        c := by
    have hr : slopeError (H W Δ) 1 (1-Δ) = residual W Δ := by
      rw [slopeError,one_mul]
      rfl
    rw [ProductEnergy.rms,prepared_pure,hr]
    exact hb s hs
  have h := ProductEnergy.rms_path (product_density N zero_le_one le_rfl).positive
    (slip_deriv (H_symm W Δ) (H_charge W Δ) 1 (1-Δ)) he
  have hz : (DiffuseSpin.shear 1 (1-Δ) 0:ℂ) • jz N = 0 := by
    rw [DiffuseSpin.shear,zero_mul,Complex.ofReal_zero]
    module
  rw [ProductEnergy.rms,prepared_pure,translate_zero,hz,sub_zero,sub_zero] at h
  exact h

theorem integrated (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖slip (H (profile A B) Δ) 1 (1-Δ) t (plusX N)‖ ≤
      16*K^2 * Real.sqrt N * d * budget K (N*d) t * |t| := by
  apply integrate_bound
  intro s hs
  rw [translate,mul_apply_eq_comp,mul_apply_eq_comp,GraphDynamics.star_time_norm (H_symm _ _)]
  refine (torque_error ha hb s).trans ?_
  have hd := ha.positive
  have hg := zero_le_one.trans (growth_lo hb)
  rw [budget,budget]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (at_most hs)) 2)
    (by positivity)) (by positivity)

theorem contrast (ha : Averages A d) (hb : Mixer B Δ K) (hn : 0 < N) (t : ℝ) :
    |magnetization (output (H (profile A B) Δ) 1 t) - 1| ≤
      2 * growth K * d * (1+|t|)^2 := by
  let v := flow (profile A B) Δ t (plusX N)
  have hv : ‖v‖ = 1 := (flow_norm _ _ _ _).trans (plusX_norm _)
  have hh : magnetization (output (H (profile A B) Δ) 1 t) - 1 =
      -(2/(N:ℝ)*expval (number N) v) := by
    rw [pure_output,magnetization,GraphCost.quench,mean,projector_trace,
      number_eq,eval_sub,expval_rsmul,eval_one,hv]
    change 2/(N:ℝ)*expval (jx N) v - 1 = _
    field_simp
    ring
  have hp := mul_nonneg (zero_le_one.trans ha.scale) (sq_nonneg ‖v‖)
  have h1 : expval (number N) v ≤ budget K (N*d) t :=
    (le_add_of_nonneg_left hp).trans ((M_eval _ _).symm.le.trans (budget_mean ha hb t))
  rw [hh,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) (number_nn _))]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2/(N:ℝ))).trans_eq ?_
  rw [budget]
  field_simp

theorem contrast_error (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    2 * growth K * d * (1+|t|)^2 ≤ errorBound N d K t := by
  have hd := ha.positive
  have hg := zero_le_one.trans (growth_lo hb)
  have h1 : 1 ≤ 16*K^2 * (N*d) * (1+|t|) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb.one)) ha.scale)
      (le_add_of_nonneg_right (abs_nonneg t))
  refine (le_mul_of_one_le_right (by positivity) h1).trans_eq ?_
  rw [errorBound,window]
  ring

theorem noise_error (ha : Averages A d) (hb : Mixer B Δ K) (hn : 0 < N) (t : ℝ) :
    2 * Ward.prepared (state N 1 0) (slip (H (profile A B) Δ) 1 (1-Δ) t) /
      Real.sqrt N ≤ errorBound N d K t := by
  rw [prepared_pure]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integrated ha hb t) (by norm_num : (0:ℝ) ≤ 2))
    (Real.sqrt_nonneg _)).trans ?_
  have hd := ha.positive
  have hg := zero_le_one.trans (growth_lo hb)
  rw [budget,div_le_iff₀ (by positivity)]
  refine le_trans (b:=2 * (16*K^2*Real.sqrt N*d *
    (growth K*(N*d)*(1+|t|)^2) * (1+|t|))) ?_ ?_
  · gcongr
    linarith
  rw [errorBound,window]
  exact le_of_eq (by ring)

theorem estimate_of_slip {t c : ℝ} (hn : 2 ≤ N)
    (hx : |magnetization (output (H W Δ) 1 t) - 1| ≤ c)
    (hy : 2 * Ward.prepared (state N 1 0) (slip (H W Δ) 1 (1-Δ) t) / Real.sqrt N ≤ c) :
    Estimate (output (H W Δ) 1 t) 1 (DiffuseSpin.shear 1 (1-Δ) t) c := by
  have hc := H_charge W Δ
  have hs := H_symm W Δ
  refine ⟨output_centered hn hs hc (H_reflection _ _) zero_le_one le_rfl t,hx,fun u v => ?_⟩
  have hu := detector_change hs hc zero_le_one le_rfl (1-Δ) t u v
  rw [detector_initial hn zero_le_one le_rfl] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hy (abs_nonneg _))

/-- A joint bound for the retained polarization and every transverse detector. -/
theorem finite (ha : Averages A d) (hb : Mixer B Δ K) (hn : 2 ≤ N) (t : ℝ) :
    Estimate (output (H (profile A B) Δ) 1 t) 1 (DiffuseSpin.shear 1 (1-Δ) t)
      (errorBound N d K t) := by
  exact estimate_of_slip hn ((contrast ha hb (by omega) t).trans (contrast_error ha hb t))
    (noise_error ha hb (by omega) t)

end Squeezing.Radius
