module

public import Squeezing.TiltedSpinHermite

@[expose] public section

/-!
# Transferring the residual noise to the interacting quench

Only errors on the two translated transverse spins are needed,
measured in the original correlated preparation. No comparison
of the full evolved density matrices is required.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

variable {B : ℕ → ℝ} {H : Op N} {E t : ℝ}

structure Comparison (σ H : Op N) (a t E : ℝ) : Prop extends Symmetric H where
  x : rms σ (translate H (jx N) t - translate (ideal N a) (jx N) t) ≤ E
  y : rms σ (translate H (jy N) t - translate (ideal N a) (jy N) t) ≤ E

theorem Comparison.error (g : Comparison σ H a t E) (d : Localized σ m B)
    (hn : 0 < N) (v : ℝ) :
    rms σ (residual H t (axis N a m v t) - target N v (curvature N a m t)) ≤
      ε N*E + envelope B a (ε N*t) (phase N t) := by
  rw [residual,target_eq,sub_sub_sub_cancel_right]
  have hh : rms σ (translate H (dy N) t - translate (ideal N a) (dy N) t) ≤ ε N*E := by
    rw [dy,translate_smul,translate_smul,←scalar_sub,rms_scale d.positive,
      abs_of_nonneg (eps_nonneg N)]
    exact mul_le_mul_of_nonneg_left g.y (eps_nonneg _)
  rw [←sub_add_sub_cancel _ (translate (ideal N a) (dy N) t)]
  exact (Ward.prepared_add d.positive).trans (add_le_add hh (d.ideal_error hn a t))

theorem Comparison.signal_error (g : Comparison σ H a t E) (d : Localized σ m B)
    (hn : 0 < N) :
    |signal σ H t - m| ≤ ε N*(ε N*E) + (|a/2*(ε N*t)| * towerCost B 1 0 + ε N*B 1) := by
  rw [signal]
  refine (abs_sub_le _ (mean σ (translate (ideal N a) (sx N) t)) _).trans
    (add_le_add ((Ward.prepared_change d.positive d.trace).trans ?_) (d.ideal_signal hn a t))
  rw [sx,translate_smul,translate_smul,←scalar_sub,←rms,rms_scale d.positive,
    abs_of_nonneg (by positivity),←mul_assoc,←sq,eps_sq]
  exact mul_le_mul_of_nonneg_left g.x (by positivity)

theorem residual_correlation (d : Density σ) (hu : star U = U) (hv : star V = V) :
    |mean σ (U*dz N)-mean σ (V*dz N)| ≤ rms σ (U-V)*rms σ (dz N) := by
  have hh := Ward.prepared_inner (A:=U-V) (B:=dz N) d.positive
  rw [star_sub U V,hu,hv,sub_mul,mean_sub] at hh
  exact hh

end Squeezing.TiltedSpin
