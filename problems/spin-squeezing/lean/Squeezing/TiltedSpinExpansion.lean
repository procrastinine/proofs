module

public import Squeezing.TiltedSpinTaylor

@[expose] public section

/-!
# A finite expansion of the normalized conjugate spin

At times much shorter than the square-root scale, the leading
nonlinear term is the charge cube. The error is explicit in the two
time variables t divided by the square root of the volume and t cubed
divided by the volume.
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

variable {B : ℕ → ℝ}

def shear (a m t : ℝ) := a*m*t

def phase (N : ℕ) (t : ℝ) := ε N^2*t^3

def curvature (N : ℕ) (a m t : ℝ) := m*a^3/6*phase N t

def response (N : ℕ) (a m t : ℝ) :=
  dy N + (shear a m t:ℂ) • dz N - (curvature N a m t:ℂ) • (dz N^3)

def remainder (B : ℕ → ℝ) (a h : ℝ) :=
  |a/2*h| * (2^1*B 2) + |-(a/2*h)^2/2| * (2^2*B 3) + |-(a/2*h)^3/6| * (2^3*B 4)

def envelope (B : ℕ → ℝ) (a h L : ℝ) :=
  |(a/2)^4*h*L/6| * towerCost B 4 0 + remainder B a h

theorem expand_cubic (hn : 0 < N) (a m t : ℝ) :
    let h := a/2*(ε N*t)
    cubic a t (dy N) - response N a m t =
      (h:ℂ) • tower N 1 (dx N m) + ((-h^2/2:ℝ):ℂ) • tower N 2 (dy N) +
        ((-h^3/6:ℝ):ℂ) • tower N 3 (dx N m) := by
  dsimp only
  rw [cubic,response,shear,curvature,phase,drift_third hn m,drift_second hn,drift_dy hn m]
  push_cast
  module

theorem rms_scale (hs : 0 ≤ σ) (r : ℝ) (T : Op N) :
    rms σ ((r:ℂ) • T) = |r| * rms σ T := by
  rw [rms,Ward.prepared_smul hs,Complex.norm_real,Real.norm_eq_abs]

theorem Localized.cubic_error (h : Localized σ m B) (hn : 0 < N) (a t : ℝ) :
    rms σ (cubic a t (dy N) - response N a m t) ≤ remainder B a (ε N*t) := by
  rw [expand_cubic hn,remainder]
  refine (Ward.prepared_add h.positive).trans (add_le_add
    ((Ward.prepared_add h.positive).trans (add_le_add ?_ ?_)) ?_)
  · rw [←rms,rms_scale h.positive]
    exact mul_le_mul_of_nonneg_left (h.tower_bound hn 1 (mono_x N m)) (abs_nonneg _)
  · rw [←rms,rms_scale h.positive]
    exact mul_le_mul_of_nonneg_left (h.tower_bound hn 2 (mono_y N m)) (abs_nonneg _)
  rw [←rms,rms_scale h.positive]
  exact mul_le_mul_of_nonneg_left (h.tower_bound hn 3 (mono_x N m)) (abs_nonneg _)

theorem Localized.ideal_error (h : Localized σ m B) (hn : 0 < N) (a t : ℝ) :
    rms σ (translate (ideal N a) (dy N) t - response N a m t) ≤
      envelope B a (ε N*t) (phase N t) := by
  have hu (s : ℝ) :
      rms σ (translate (ideal N a) (drift N a (drift N a (drift N a (drift N a (dy N))))) s) ≤
        |(a/2)^4*ε N^3| * towerCost B 4 0 := by
    rw [drift_fourth hn,translate_smul,rms_scale h.positive]
    exact mul_le_mul_of_nonneg_left (h.plane hn a s 4 .y) (abs_nonneg _)
  have ht := taylor_estimate h.positive a t (dy N) hu
  rw [show translate (ideal N a) (dy N) t - response N a m t =
    translate (ideal N a) (dy N) t - cubic a t (dy N) + (cubic a t (dy N) - response N a m t)
    by abel]
  refine (Ward.prepared_add h.positive).trans ((add_le_add ht (h.cubic_error hn a t)).trans_eq ?_)
  rw [envelope,phase,show (a/2)^4*(ε N*t)*(ε N^2*t^3)/6 =
    t^4/6*((a/2)^4*ε N^3) by ring,abs_mul (t^4/6),abs_div,abs_pow t,
    abs_of_pos (by norm_num : (0:ℝ)<6),mul_assoc (|t|^4/6)]

theorem Localized.ideal_signal (h : Localized σ m B) (hn : 0 < N) (a t : ℝ) :
    |mean σ (translate (ideal N a) (sx N) t) - m| ≤
      |a/2*(ε N*t)| * towerCost B 1 0 + ε N * B 1 := by
  have hu (s : ℝ) : rms σ (translate (ideal N a) (drift N a (sx N)) s) ≤
      |a/2*ε N| * towerCost B 1 0 := by
    rw [drift_sx hn,translate_smul,rms_scale h.positive,abs_neg]
    exact mul_le_mul_of_nonneg_left (h.plane hn a s 1 .y) (abs_nonneg _)
  have ht := rms_path (s:=0) (t:=t) h.positive (derivative a (sx N)) (fun s _ => hu s)
  rw [translate_zero,sub_zero] at ht
  have hs : |mean σ (sx N)-m| ≤ ε N*B 1 := by
    rw [sx,pole hn m,mean_add,mean_scale,mean_scale,mean_one h.trace,mul_one,add_sub_cancel_left,
      abs_mul,abs_of_nonneg (eps_nonneg N)]
    exact mul_le_mul_of_nonneg_left (h.mean_bound hn (mono_x N m)) (eps_nonneg _)
  refine (abs_sub_le _ (mean σ (sx N)) _).trans (add_le_add
    ((Ward.prepared_change h.positive h.trace).trans (ht.trans_eq ?_)) hs)
  rw [←mul_assoc (a/2) (ε N) t,abs_mul (a/2*ε N) t]
  ring

end Squeezing.TiltedSpin
