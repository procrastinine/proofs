module

public import Squeezing.TiltedSpinScale

@[expose] public section

/-!
# Scaled Lie brackets and the discrete Gaussian integration identity

For normalized spins, commuting Y with a power of Q replaces each
factor in turn by the magnetization density plus the centered
longitudinal fluctuation divided by the square root of the volume.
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

def slope (N k : ℕ) := I • (dz N^k*dy N - dy N*dz N^k)

theorem slope_eq (N k : ℕ) :
    slope N k = ((ε N^(k+1):ℝ):ℂ) • slopeOp N k := by
  rw [slope,slopeOp,dz_power,dy,scalar_mul,scalar_mul,mul_scalar,mul_scalar,
    smul_smul,smul_smul,mul_comm (ε N:ℂ),←scalar_sub,smul_smul,smul_smul,
    pow_succ,Complex.ofReal_mul,mul_comm I]

theorem Equilibrium.scaled_recurrence (h : Equilibrium σ p) (k : ℕ) :
    mean σ (slope N k) = 2*p*mean σ (dz N^(k+1)) := by
  rw [slope_eq,mean_scale,h.recurrence,dz_power,mean_scale]
  ring

theorem Equilibrium.scaled_cross (h : Equilibrium σ p) (k : ℕ) :
    mean σ (dy N * dz N^k) = 0 := by
  rw [dz_power,dy,scalar_mul,mul_scalar,mean_scale,mean_scale,h.orthogonal,mul_zero,mul_zero]

theorem Equilibrium.scaled_isotropic (h : Equilibrium σ p) :
    mean σ (dy N^2) = mean σ (dz N^2) := by
  rw [dy,dz,sq,sq,scalar_mul,scalar_mul,mul_scalar,mul_scalar,
    mean_scale,mean_scale,mean_scale,mean_scale,←sq,←sq,h.isotropic]

theorem lie_y (hn : 0 < N) (m : ℝ) :
    I • (dz N * dy N - dy N * dz N) =
      (m:ℂ) • (1:Op N) + (ε N:ℂ) • dx N m := by
  have he := slope_eq N 1
  rw [slope,pow_one,slope_one] at he
  rw [he,show 1+1=2 by rfl,eps_sq,pole hn]

theorem lie_x (N : ℕ) (m : ℝ) :
    I • (dz N * dx N m - dx N m * dz N) = -((ε N:ℂ) • dy N) := by
  have hz : jz N*jx N - jx N*jz N = I • jy N := (spin_algebra N).2.2
  calc
    _ = (ε N:ℂ) • ((ε N:ℂ) • (I • (jz N*jx N-jx N*jz N))) := by
      rw [dz,dx,deviationX]
      simp only [scalar_mul,mul_scalar,mul_sub,sub_mul,mul_one,one_mul]
      module
    _ = _ := by rw [hz,smul_smul I I,Complex.I_mul_I,dy]; module

theorem slope_step (hn : 0 < N) (m : ℝ) (k : ℕ) :
    slope N (k+1) = dz N * slope N k +
      ((m:ℂ) • (1:Op N) + (ε N:ℂ) • dx N m) * dz N^k := by
  rw [←lie_y hn m,slope,slope,pow_succ',mul_scalar,scalar_mul,
    mul_sub,sub_mul,mul_assoc (dz N) (dz N^k),mul_assoc (dz N) (dy N),
    mul_assoc (dy N) (dz N),scalar_sub,scalar_sub,scalar_sub]
  abel

theorem slope_formula (hn : 0 < N) (m : ℝ) (k : ℕ) :
    slope N (k+1) = ∑ i ∈ range (k+1), dz N^i *
      ((m:ℂ) • (1:Op N) + (ε N:ℂ) • dx N m) * dz N^(k-i) := by
  induction k with
  | zero => simpa [slope] using lie_y hn m
  | succ k ih =>
    rw [slope_step hn m (k+1),ih]
    conv_rhs => rw [sum_range_succ',pow_zero,one_mul,Nat.sub_zero]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right,pow_succ' (dz N) i]
    simp only [mul_assoc]

end Squeezing.TiltedSpin
