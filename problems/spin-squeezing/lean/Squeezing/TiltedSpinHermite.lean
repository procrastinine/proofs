module

public import Squeezing.TiltedSpinSandwich

@[expose] public section

/-!
# Projecting out the charge component of the cubic bend

Subtracting the linear part of the third Hermite polynomial makes
the remaining noise asymptotically orthogonal to the measured charge.
The projection uses only the limiting charge variance.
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

def hermite (N : ℕ) (v : ℝ) := dz N^3 - ((3*v:ℝ):ℂ) • dz N

def target (N : ℕ) (v c : ℝ) := dy N - (c:ℂ) • hermite N v

def axis (N : ℕ) (a m v t : ℝ) := shear a m t - 3*v*curvature N a m t

def width (v c : ℝ) := Real.sqrt (v+6*c^2*v^3)

theorem width_pos {v : ℝ} (hv : 0 < v) (c : ℝ) : 0 < width v c := by
  unfold width
  positivity

theorem width_sq {v : ℝ} (hv : 0 < v) (c : ℝ) : width v c ^ 2 = v+6*c^2*v^3 :=
  Real.sq_sqrt (by positivity)

theorem target_eq (N : ℕ) (a m v t : ℝ) :
    target N v (curvature N a m t) =
      response N a m t - (axis N a m v t:ℂ) • dz N := by
  rw [target,hermite,response,axis]
  push_cast
  module

theorem hermite_star (N : ℕ) (v : ℝ) : star (hermite N v) = hermite N v := by
  rw [hermite,star_sub (dz N^3) (((3*v:ℝ):ℂ) • dz N),star_pow,dz_star,
    scaled_star (dz_star N)]

theorem target_star (N : ℕ) (v c : ℝ) : star (target N v c) = target N v c := by
  rw [target,star_sub (dy N) ((c:ℂ) • hermite N v),dy_star,scaled_star (hermite_star _ _)]

theorem hermite_cross (σ : Op N) (v : ℝ) : mean σ (hermite N v * dz N) =
    mean σ (dz N^4) - 3*v*mean σ (dz N^2) := by
  rw [hermite,sub_mul,scalar_mul,mean_sub,mean_scale,pow_succ (dz N) 3,sq]

theorem hermite_square (σ : Op N) (v : ℝ) : mean σ (hermite N v ^ 2) =
    mean σ (dz N^6) - 6*v*mean σ (dz N^4) + 9*v^2*mean σ (dz N^2) := by
  rw [hermite,sq,sub_mul,mul_sub,mul_sub,scalar_mul,scalar_mul,mul_scalar,mul_scalar,
    mean_sub,mean_sub,mean_sub,mean_scale,mean_scale,mean_scale,mean_scale,
    ←pow_add,←pow_succ,←pow_succ',←sq]
  ring

namespace Equilibrium

theorem target_cross (h : Equilibrium σ p) (v c : ℝ) :
    mean σ (target N v c * dz N) =
      -c*(mean σ (dz N^4)-3*v*mean σ (dz N^2)) := by
  have ht := h.scaled_cross 1
  rw [pow_one] at ht
  rw [target,sub_mul,scalar_mul,mean_sub,mean_scale,ht,hermite_cross]
  ring

theorem target_square (h : Equilibrium σ p) (v c : ℝ) :
    mean σ (target N v c ^ 2) =
      mean σ (dz N^2) + c^2*(mean σ (dz N^6) - 6*v*mean σ (dz N^4) + 9*v^2*mean σ (dz N^2)) := by
  have ht := h.scaled_cross 1
  rw [pow_one] at ht
  have ho : mean σ (dy N * hermite N v) = 0 := by
    rw [hermite,mul_sub,mul_scalar,mean_sub,mean_scale,ht,h.scaled_cross]
    ring
  rw [target,sq,sub_mul,mul_sub,mul_sub,scalar_mul,scalar_mul,mul_scalar,mul_scalar,
    mean_sub,mean_sub,mean_sub,mean_scale,mean_scale,mean_scale,mean_scale,
    swap h.toDensity (hermite_star _ _) (dy_star _),ho,←sq,←sq,h.scaled_isotropic,hermite_square]
  ring

end Equilibrium

end Squeezing.TiltedSpin
