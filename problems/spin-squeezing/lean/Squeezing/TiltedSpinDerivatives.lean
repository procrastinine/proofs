module

public import Squeezing.TiltedSpinFlow

@[expose] public section

/-!
# The cubic curvature for the physical spin

The first derivative contains the shear. At third order, the pure
charge cube contributes on the cubic time scale while the remaining
words are smaller by one power of the inverse square root.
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

theorem tower_sum (k l : ℕ) (T : Op N) :
    tower N k (tower N l T) = tower N (k+l) T := by
  rw [tower,tower,tower,pow_add,mul_apply_eq_comp]

theorem tower_cube (N : ℕ) : tower N 2 (dz N) = (4:ℂ) • (dz N^3) := by
  rw [tower_succ,tower_succ,tower_zero,sym_eq,sym_eq,mul_add,add_mul,pow_succ,sq]
  simp only [mul_assoc]
  module

theorem drift_second (hn : 0 < N) (a : ℝ) :
    drift N a (drift N a (dy N)) =
      ((-(a/2*ε N)^2:ℝ):ℂ) • tower N 2 (dy N) := by
  rw [drift_dy hn 0,map_add,map_smul,map_smul,drift_dz,drift_tower,drift_dx,map_smul,tower_sum]
  push_cast
  module

theorem drift_third (hn : 0 < N) (m a : ℝ) :
    drift N a (drift N a (drift N a (dy N))) =
      ((-m*a^3*ε N^2:ℝ):ℂ) • (dz N^3) + ((-(a/2*ε N)^3:ℝ):ℂ) • tower N 3 (dx N m) := by
  rw [drift_second hn,map_smul,drift_tower,drift_dy hn m,map_add,map_smul,map_smul,
    tower_sum,tower_cube]
  push_cast
  module

theorem drift_fourth (hn : 0 < N) (a : ℝ) :
    drift N a (drift N a (drift N a (drift N a (dy N)))) =
      (((a/2)^4*ε N^3:ℝ):ℂ) • tower N 4 (sy N) := by
  rw [drift_third hn 0,map_add,map_smul,drift_dz_cube,map_smul,drift_tower,
    drift_dx,map_smul,tower_sum,sy_eq,map_smul]
  push_cast
  module

theorem derivative (a : ℝ) (T : Op N) (t : ℝ) :
    HasDerivAt (translate (ideal N a) T) (translate (ideal N a) (drift N a T) t) t :=
  derivative_at (ideal_symmetric N a) T t

end Squeezing.TiltedSpin
