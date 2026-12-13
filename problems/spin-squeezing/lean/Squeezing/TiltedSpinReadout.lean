module

public import Squeezing.TiltedSpinExpansion
public import Squeezing.DiffuseParity
public import Squeezing.MixedNoiseAverage

@[expose] public section

/-!
# A transverse detector for an arbitrary charge variance

When the evolution preserves the spin half-turn, both transverse means
vanish. A freely chosen shear of the readout plane then gives a useful
expression for the actual witness in terms of the initial state.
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

open Parity
variable {H : Op N} {q : ℝ}

def output (σ H : Op N) (t : ℝ) := evolve (propagator H t) σ
def signal (σ H : Op N) (t : ℝ) := mean σ (translate H (sx N) t)
def residual (H : Op N) (t r : ℝ) := translate H (dy N) t - (r:ℂ) • dz N

structure Symmetric (H : Op N) : Prop where
  hamiltonian : H.toLinearMap.IsSymmetric
  charge : Commute H (jz N)
  reflect : ∀ v, allX N (H v) = H (allX N v)

theorem Symmetric.transverse_zero (h : Symmetric H) (hx : Commute σ (jx N)) (t u v : ℝ) :
    mean (output σ H t) (transverse N u v) = 0 := by
  let R := DiffuseSpin.reflect N
  have hc : Commute H R := ContinuousLinearMap.ext fun v => (h.reflect v).symm
  have hu := (propagator_commutes hc t).symm
  have hv : Commute R (star (propagator H t)) := by
    have he : star R = R := by
      apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro x y
      have hh := (allX N).inner_map_map x (allX N y)
      rw [FieldGround.allX_twice] at hh
      exact hh
    exact Commute.star_right (by rw [he]; exact hu)
  have hw : Commute R σ := ContinuousLinearMap.ext (reflection_of_x hx)
  have hr := (hu.mul_right hw).mul_right hv
  have hs : R * R = 1 := ContinuousLinearMap.ext FieldGround.allX_twice
  have ho : transverse N u v*R = -(R*transverse N u v) := by
    apply ContinuousLinearMap.ext
    intro x
    change transverse N u v (allX N x) = -allX N (transverse N u v x)
    rw [allX_transverse,neg_neg]
  rw [output,mean,cyclic,evolve,GraphEnergy.MeanField.trace_anti hs ho hr,Complex.zero_re]

theorem signal_eq (σ H : Op N) (t : ℝ) : magnetization (output σ H t) = 2*signal σ H t := by
  rw [magnetization,output,Pointer.after_mean,signal,sx,translate_smul,mean_scale]
  ring

theorem residual_star (H : Op N) (t r : ℝ) :
    star (residual H t r) = residual H t r := by
  rw [residual,star_sub (translate H (dy N) t) ((r:ℂ) • dz N),←translate_star,dy_star,
    scaled_star (dz_star _)]

theorem Symmetric.axis (h : Symmetric H) (t r u v : ℝ) :
    (ε N:ℂ) • translate H (transverse N u v) t =
      (u:ℂ) • residual H t r + ((r*u+v:ℝ):ℂ) • dz N := by
  rw [transverse_split,←jy,GraphEnergy.rotate_add,translate_smul,translate_smul,
    translate_unchanged h.hamiltonian h.charge,residual,dy,dz,translate_smul]
  push_cast
  module

def quadratic (σ T : Op N) (r u v : ℝ) :=
  mean σ (T^2)*u^2 + 2*mean σ (T*dz N)*u*(r*u+v) + mean σ (dz N^2)*(r*u+v)^2

theorem combination (d : Density σ) (ht : star T = T) (r u v : ℝ) :
    mean σ (((u:ℂ) • T + ((r*u+v:ℝ):ℂ) • dz N)^2) = quadratic σ T r u v := by
  rw [sq,add_mul,mul_add,mul_add]
  simp only [scalar_mul,mul_scalar,mean_add,mean_scale,swap d (dz_star N) ht,
    quadratic,sq T,sq (dz N)]
  ring

theorem Symmetric.quadratic_eq (h : Symmetric H) (d : Density σ) (t r u v : ℝ) :
    4/(N:ℝ) * mean (output σ H t) ((transverse N u v)^2) =
      4*quadratic σ (residual H t r) r u v := by
  have he := combination d (residual_star H t r) r u v
  rw [←h.axis,sq,scalar_mul,mul_scalar,mean_scale,mean_scale,←mul_assoc,←sq,eps_sq] at he
  rw [output,Pointer.after_mean,sq,translate_mul h.hamiltonian,←he]
  ring

theorem Symmetric.witness (h : Symmetric H) (hn : 0 < N) (d : Equilibrium σ p) (t r : ℝ) :
    Witness (output σ H t) q ↔ signal σ H t ≠ 0 ∧ ∃ u v : ℝ, u^2+v^2 = 1 ∧
      quadratic σ (residual H t r) r u v ≤ q * signal σ H t ^2 := by
  have hy : mean (output σ H t) (jy N) = 0 := h.transverse_zero d.invariant t 1 0
  have hz : mean (output σ H t) (jz N) = 0 := by
    rw [←PathQuench.transverse_z,h.transverse_zero d.invariant]
  rw [witness_plane_general hn hy hz,signal_eq,ne_eq,mul_eq_zero,
    or_iff_right (by norm_num : (2:ℝ) ≠ 0)]
  refine and_congr_right fun _ => exists_congr fun u => exists_congr fun v =>
    and_congr_right fun _ => ?_
  rw [←transverse_normalized,h.quadratic_eq d.toDensity t r]
  constructor <;> intro e <;> linarith only [e]

end Squeezing.TiltedSpin
