module

public import Squeezing.GraphSpinQuenchMoments

@[expose] public section

/-!
# The initial signal, covariance and noise derivatives in physical time
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

open Mixed MixedNoise GraphCost

theorem derivative (T U : Mat N) (F : Op N) (c : ℝ) :
    deriv (fun t => c * mean (quench (pair T U) t) F) =
      fun t => c * mean (quench (pair T U) t) (flow T U F) := by
  funext t
  let ev := Complex.reCLM.comp
    (((innerSL ℂ (plusX N)).comp
      (ContinuousLinearMap.apply ℂ (Space N) (plusX N))).restrictScalars ℝ)
  simp only [mean_translation]
  exact ((ev.hasFDerivAt.comp_hasDerivAt t
    (Velocity.derivative_at (pair_symmetric T U) F t)).const_mul c).deriv

theorem initial_rates (T U : Mat N) (F : Op N) (c : ℝ) :
    deriv (fun t => c * mean (quench (pair T U) t) F) 0 =
        c * expval (flow T U F) (plusX N) ∧
    iteratedDeriv 2 (fun t => c * mean (quench (pair T U) t) F) 0 =
        c * expval (flow T U (flow T U F)) (plusX N) := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,derivative,derivative]
  simp only [mean_translation,Velocity.translate_zero,expval,and_self]

namespace Bonds
variable (h : Bonds T U)
include h

theorem signal_rates :
    deriv (fun t => magnetization (quench (pair T U) t)) 0 = 0 ∧
    iteratedDeriv 2 (fun t => magnetization (quench (pair T U) t)) 0 =
      -frob (T-U)/(4*N) := by
  have hh := initial_rates T U (jx N) (2/N)
  rw [h.initial_x,h.loss,mul_zero] at hh
  exact ⟨hh.1,hh.2.trans (by ring)⟩

theorem cross_rates :
    deriv (fun t => cross (quench (pair T U) t)) 0 =
        (∑ i, degree (T-U) i)/(2*N) ∧
    iteratedDeriv 2 (fun t => cross (quench (pair T U) t)) 0 = 0 := by
  have hh := initial_rates T U (jy N*jz N+jz N*jy N) (2/N)
  rw [h.initial_cross,h.twice_cross,mul_zero] at hh
  exact ⟨hh.1.trans (by ring),hh.2⟩

theorem noise_rates :
    deriv (fun t => secondY (quench (pair T U) t)) 0 = 0 ∧
    iteratedDeriv 2 (fun t => secondY (quench (pair T U) t)) 0 =
      ((∑ i, (degree (T-U) i)^2)-frob (T-U))/(2*N) := by
  have hh := initial_rates T U ((jy N)^2) (4/N)
  rw [h.initial_variance,h.twice_variance,mul_zero] at hh
  exact ⟨hh.1,hh.2.trans (by ring)⟩

theorem residual_rate (b : ℝ) :
    ‖flow T U (jy N) (plusX N) - ((b:ℂ)/2) • jz N (plusX N)‖^2 =
      (∑ i, (degree (T-U) i - b)^2)/16 := by
  have he : flow T U (jy N) (plusX N) - ((b:ℂ)/2) • jz N (plusX N) =
      (1/2:ℂ) • row Z (fun i => degree (T-U) i - b) (plusX N) := by
    rw [h.slope_y,as_row_z]
    simp only [row,sum_apply,smul_apply,smul_sum,←sum_sub_distrib,Complex.ofReal_sub,
      Complex.ofReal_one]
    exact sum_congr rfl fun i _ => by module
  rw [he,norm_smul,mul_pow,row_norm_z]
  norm_num
  ring

end Bonds

end Squeezing.GraphSpin.Quench
