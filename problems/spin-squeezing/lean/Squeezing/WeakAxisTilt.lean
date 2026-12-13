module

public import Squeezing.WeakAxisForms

@[expose] public section

/-!
# Bounds for every real tilt, without changing the input vector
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

namespace Interval
variable (p : Interval N r g a)
include p

theorem kinetic_bound (v : Space N) :
    expval (kinetic N) v ≤ 2*expval (generator N g) v + 4*g*a*‖v‖^2 := by
  rw [←budget_eval]
  apply le_trans _ (p.comparison v)
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.large
  rw [reference_eval]
  exact le_add_of_nonneg_right (by positivity)

theorem reference_bound (v : Space N) :
    2*g*‖v‖^2 ≤ expval (reference N g a) v := by
  rw [reference_eval]
  have hg := p.positive
  linear_combination kinetic_nn v + (2*g*‖v‖^2)*p.large

theorem budget_bound (v : Space N) :
    2*g*a*‖v‖^2 ≤ expval (budget N g a) v := by
  apply le_trans _ (p.comparison v)
  rw [reference_eval]
  exact le_add_of_nonneg_left (kinetic_nn v)

theorem reference_nn (v : Space N) : 0 ≤ expval (reference N g a) v :=
  le_trans (mul_nonneg (mul_nonneg (by norm_num) p.positive.le) (sq_nonneg _))
    (p.reference_bound v)

theorem budget_nn (v : Space N) : 0 ≤ expval (budget N g a) v :=
  (p.reference_nn v).trans (p.comparison v)

theorem plane_sum (v : Space N) :
    expval (planeY N) v + expval (axial N) v ≤ expval (Radius.number N) v := by
  have hn : 1 < N := by have hl := p.length; have hr := p.proper; omega
  have hh := Clipped.Path.cycle_pair (y:=1) (z:=0) (by norm_num) hn v
  simpa [cycle_expansion] using hh

theorem lower_y (v : Space N) :
    -(g*expval (planeY N) v) ≤ expval (reference N g a) v/2 := by
  simpa [cycle_expansion] using p.lower v (y:=1) (z:=0) (by norm_num)

theorem lower_z (v : Space N) :
    -(g*expval (axial N) v) ≤ expval (reference N g a) v/2 := by
  simpa [cycle_expansion] using p.lower v (y:=0) (z:=1) (by norm_num)

theorem upper_y (v : Space N) :
    g*expval (planeY N) v + expval (reference N g a) v/2 ≤
      g*expval (count N) v + expval (reference N g a) v := by
  rw [count_eval]
  have hg := p.positive
  linear_combination g*p.plane_sum v + p.lower_z v + g*sq_nonneg ‖v‖

theorem upper_z (v : Space N) :
    g*expval (axial N) v + expval (reference N g a) v/2 ≤
      expval (budget N g a) v/2 := by
  rw [reference_eval,budget_eval,generator_eval]
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.large
  linear_combination kinetic_nn v / 2 + (g*a)*sq_nonneg ‖v‖

theorem tilt_one (v : Space N) (z : ℝ) :
    -(z*g*expval (mixed N) v) ≤
    g*expval (planeY N) v + expval (reference N g a) v/2 +
    z^2*(g*expval (axial N) v + expval (reference N g a) v/2) := by
  let m := 1 + z^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : (1/Real.sqrt m)^2 + (z/Real.sqrt m)^2 = 1 := by
    rw [div_pow,div_pow,Real.sq_sqrt hm.le,←add_div,one_pow]
    exact div_self hm.ne'
  have h := mul_le_mul_of_nonneg_left (p.lower v hs) hm.le
  rw [cycle_expansion,div_pow,div_pow,div_mul_div_comm,
    Real.sq_sqrt hm.le,←sq,Real.sq_sqrt hm.le] at h
  field_simp at h
  dsimp [m] at h
  linarith only [h]

theorem tilt (v : Space N) (c : ℝ) :
    |c*g*expval (mixed N) v| ≤
    g*expval (planeY N) v + expval (reference N g a) v/2 +
    c^2*(g*expval (axial N) v + expval (reference N g a) v/2) := by
  apply abs_le.mpr
  exact ⟨by linarith only [p.tilt_one v c],by linarith only [p.tilt_one v (-c)]⟩

theorem trade (v : Space N) (hc : 1 ≤ c) :
    |c*g*expval (mixed N) v| ≤
    g*expval (count N) v + 2*c^2*expval (budget N g a) v := by
  apply le_trans (p.tilt v c)
  have h := one_le_pow₀ (n:=2) hc
  have h' := p.budget_nn v
  linear_combination p.upper_y v + c^2*p.upper_z v + p.comparison v +
    (expval (budget N g a) v)*h + c^2*h'/2

theorem rough (v : Space N) :
    |g*expval (mixed N) v| ≤
      g*expval (count N) v + 2*expval (reference N g a) v := by
  have h := p.tilt v 1
  rw [one_mul,one_pow,one_mul] at h
  apply h.trans
  rw [count_eval]
  have hg := p.positive
  linear_combination g*p.plane_sum v + g*sq_nonneg ‖v‖ + p.reference_nn v

end Interval
end Squeezing.WeakAxis
