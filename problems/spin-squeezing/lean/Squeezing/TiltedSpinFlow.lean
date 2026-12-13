module

public import Squeezing.TiltedSpinPlane

@[expose] public section

/-!
# Derivatives under the one-axis twisting Hamiltonian

Writing the generator on the normalized fluctuations separates a
linear shear from the terms containing a small inverse square root.
The anticommutator operation commutes with this generator.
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

open GraphEnergy (ad ad_eq ad_mul)

def drift (N : ℕ) (a : ℝ) : Module.End ℂ (Op N) := I • ad (ideal N a)

theorem drift_eq (a : ℝ) (T : Op N) :
    drift N a T = I • (ideal N a*T-T*ideal N a) := rfl

theorem drift_mul (a : ℝ) (U V : Op N) :
    drift N a (U*V) = drift N a U*V + U*drift N a V := by
  change I • ad (ideal N a) (U*V) =
    I • ad (ideal N a) U*V + U*(I • ad (ideal N a) V)
  rw [ad_mul,smul_add,scalar_mul,mul_scalar]

theorem drift_dz (N : ℕ) (a : ℝ) : drift N a (dz N) = 0 := by
  rw [dz,map_smul,drift_eq,(ideal_charge N a).eq,sub_self]
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem drift_dz_cube (N : ℕ) (a : ℝ) : drift N a (dz N^3) = 0 := by
  rw [pow_succ,sq,drift_mul,drift_mul,drift_dz]
  simp

theorem drift_sym (a : ℝ) (T : Op N) : drift N a (sym N T) = sym N (drift N a T) := by
  rw [sym_eq,map_add,drift_mul,drift_mul,drift_dz,sym_eq]
  simp

theorem drift_tower (a : ℝ) (T : Op N) (k : ℕ) :
    drift N a (tower N k T) = tower N k (drift N a T) := by
  induction k with
  | zero => rw [tower_zero,tower_zero]
  | succ k ih => rw [tower_succ,tower_succ,drift_sym,ih]

theorem ideal_eq (N : ℕ) (a : ℝ) : ideal N a = ((a/2:ℝ):ℂ) • (dz N)^2 := by
  rw [ideal,dz_power,eps_sq,smul_smul,←Complex.ofReal_mul,
    show a/(2*N) = a/2*(N:ℝ)⁻¹ by ring]

theorem drift_bracket (a : ℝ) (T : Op N) :
    drift N a T = ((a/2:ℝ):ℂ) • sym N (I • (dz N*T-T*dz N)) := by
  have he : (dz N)^2*T-T*(dz N)^2 = dz N*(dz N*T-T*dz N)+(dz N*T-T*dz N)*dz N := by
    simp only [sq,mul_sub,sub_mul,mul_assoc]
    abel
  rw [drift_eq,ideal_eq,scalar_mul,mul_scalar,←scalar_sub,he,sym_eq,mul_scalar,scalar_mul]
  module

theorem drift_dx (N : ℕ) (m a : ℝ) :
    drift N a (dx N m) = ((-(a/2*ε N):ℝ):ℂ) • tower N 1 (dy N) := by
  rw [drift_bracket,lie_x,map_neg,map_smul,tower_succ,tower_zero,Complex.ofReal_neg,
    Complex.ofReal_mul (a/2)]
  module

theorem drift_dy (hn : 0 < N) (m a : ℝ) :
    drift N a (dy N) = ((a*m:ℝ):ℂ) • dz N + ((a/2*ε N:ℝ):ℂ) • tower N 1 (dx N m) := by
  have he : sym N (1:Op N) = dz N+dz N := by rw [sym_eq,mul_one,one_mul]
  rw [drift_bracket,lie_y hn m,map_add,map_smul,map_smul,he,tower_succ,tower_zero]
  push_cast
  module

theorem drift_sx (hn : 0 < N) (a : ℝ) :
    drift N a (sx N) = ((-(a/2*ε N):ℝ):ℂ) • tower N 1 (sy N) := by
  have he : drift N a (1:Op N) = 0 := by
    rw [drift_eq,mul_one,one_mul,sub_self]
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [sx,pole hn 0,map_add,map_smul,map_smul,he,drift_dx,sy_eq,map_smul]
  push_cast
  module

end Squeezing.TiltedSpin
