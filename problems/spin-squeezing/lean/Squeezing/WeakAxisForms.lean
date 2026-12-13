module

public import Squeezing.WeakAxisWeight
public import Squeezing.GraphEnergyClippedPathCycleBounds

@[expose] public section

/-!
# The positive energy and the cost of a transverse spin tilt
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {g c h t a : ℝ} {v w : Space N}

open Clipped.Path (cycleBonds cycleEnergy)
variable {r : ℕ} {y z : ℝ}


/-- Comparison with the nearest-neighbor exchange on intervals of length r. -/
structure Interval (N r : ℕ) (g a : ℝ) : Prop where
  length : 0 < r
  proper : r < N
  scale : (N:ℝ)/r ≤ a
  positive : 0 < g
  small : 4*g*r*(r+1) ≤ 1

/-- Number of reversals, shifted by one to be positive definite. -/
def count (N : ℕ) := Radius.M N 1

def planeY (N : ℕ) [NeZero N] := ∑ i : Fin N, site Y i * site Y (i+1)

def mixed (N : ℕ) [NeZero N] := ∑ i : Fin N,
  (site Y i * site Z (i+1) + site Z i * site Y (i+1))

/-- The conserved generator with a shift chosen using the interval bound. -/
def budget (N : ℕ) [NeZero N] (g a : ℝ) :=
  (2:ℂ) • generator N g + ((4*g*a:ℝ):ℂ) • (1:Op N)

def reference (N : ℕ) [NeZero N] (g a : ℝ) :=
  kinetic N + ((2*g*a:ℝ):ℂ) • (1:Op N)

omit [NeZero N] in
theorem count_eval (v : Space N) :
    expval (count N) v = ‖v‖^2 + expval (Radius.number N) v := by
  rw [count,Radius.M_eval,one_mul]

omit [NeZero N] in
theorem count_nn (v : Space N) : ‖v‖^2 ≤ expval (count N) v := by
  rw [count_eval]
  exact le_add_of_nonneg_right (Radius.number_nn _)

omit [NeZero N] in
theorem count_pos (v : Space N) (hv : ‖v‖ = 1) : 0 < expval (count N) v := by
  apply lt_of_lt_of_le _ (count_nn _)
  rw [hv]
  norm_num

omit [NeZero N] in
theorem count_norm (v : Space N) : ‖v‖ ≤ ‖count N v‖ := by
  simpa only [one_mul,count] using Radius.M_lower 1 v

omit [NeZero N] in
theorem count_star (N : ℕ) : star (count N) = count N := Radius.M_star _ _

theorem budget_star (N : ℕ) [NeZero N] (g a : ℝ) :
    star (budget N g a) = budget N g a := by
  rw [budget,star_add _ (((4*g*a:ℝ):ℂ) • (1:Op N)),star_smul (2:ℂ) (generator N g),
    star_smul _ (1:Op N),star_one,Complex.star_def,Complex.conj_ofReal,
    generator_star,map_ofNat]

theorem reference_star (N : ℕ) [NeZero N] (g a : ℝ) :
    star (reference N g a) = reference N g a := by
  rw [reference,star_add _ (((2*g*a:ℝ):ℂ) • (1:Op N)),star_smul _ (1:Op N),star_one,
    Complex.star_def,Complex.conj_ofReal,kinetic_star]

theorem budget_eval (g a : ℝ) (v : Space N) :
    expval (budget N g a) v =
      2 * expval (generator N g) v + 4*g*a*‖v‖^2 := by
  rw [budget,form_add,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,expval_rsmul,expval_rsmul,eval_one]

theorem reference_eval (g a : ℝ) (v : Space N) :
    expval (reference N g a) v = expval (kinetic N) v + 2*g*a*‖v‖^2 := by
  rw [reference,form_add,expval_rsmul,eval_one]

theorem cycle_expansion (v : Space N) (y z : ℝ) :
    cycleBonds v y z =
      y^2 * expval (planeY N) v + z^2 * expval (axial N) v +
        y*z * expval (mixed N) v := by
  have hi (i : Fin N) :
      Clipped.Path.field y z i * Clipped.Path.field y z (i+1) =
      ((y^2:ℝ):ℂ) • (site Y i * site Y (i+1)) +
      ((z^2:ℝ):ℂ) • (site Z i * site Z (i+1)) +
      ((y*z:ℝ):ℂ) • (site Y i * site Z (i+1) + site Z i * site Y (i+1)) := by
    simp only [Clipped.Path.field,add_mul,mul_add,GibbsSymmetry.scalar_mul,
      GibbsSymmetry.mul_scalar]
    push_cast
    module
  simp only [cycleBonds,hi,form_add,expval_rsmul,sum_add_distrib,←mul_sum,
    mixed,planeY,axial,eval_sum]

namespace Interval

variable (p : Interval N r g a)
include p

omit [NeZero N] in
theorem large : 1 ≤ a := by
  refine le_trans ?_ p.scale
  have hh : 0 < (r:ℝ) := by exact_mod_cast p.length
  rw [one_le_div hh]
  exact_mod_cast p.proper.le

theorem lower_unit (hv : ‖v‖ = 1) (hy : y^2+z^2=1) :
    -g*cycleBonds v y z ≤ expval (reference N g a) v / 2 := by
  have h := Clipped.Path.cycle_lower hy hv p.length p.proper
  rw [←kinetic_eval] at h
  rw [reference_eval,hv,one_pow]
  have hg := p.positive
  have hk := kinetic_nn v
  linear_combination g*h + g*p.scale + (expval (kinetic N) v / 2)*p.small

theorem lower (v : Space N) (hy : y^2+z^2=1) :
    -g*cycleBonds v y z ≤ expval (reference N g a) v / 2 := by
  by_cases h : v = 0
  · simp [h,cycleBonds,expval]
  obtain ⟨u,hu,e⟩ := normalize_vector h
  have hh := mul_le_mul_of_nonneg_left (p.lower_unit hu hy) (sq_nonneg ‖v‖)
  rw [cycle_expansion] at hh
  rw [cycle_expansion,e,eval_scaled,eval_scaled,eval_scaled,eval_scaled]
  linarith only [hh]

theorem comparison (v : Space N) :
    expval (reference N g a) v ≤ expval (budget N g a) v := by
  have h := p.lower v (y:=0) (z:=1) (by norm_num)
  rw [←axial_eval,reference_eval] at h
  rw [reference_eval,budget_eval,generator_eval]
  linarith

end Interval
end Squeezing.WeakAxis
