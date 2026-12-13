module

public import Squeezing.GraphEnergyTorqueRotation
public import Squeezing.Axial

@[expose] public section

/-!
# Form bounds for the three physical torques

Both rotations in the second-harmonic identity preserve the Casimir,
and thus preserve the entire right hand side of the graph estimate.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open Conjecture Velocity Mixed

variable {N : ℕ} {D E : Op N} {x y z : Mat N} {b : ℝ}

theorem deficit_commute (hd : Commute (casimir N) D) : Commute D (deficit N) :=
  (commute_scale (Commute.one_right D) _).sub_right (commute_scale hd.symm _)

theorem translated_form (D E : Op N) (v : Space N) (t : ℝ) :
    expval (translate D E t) v = expval E (propagator D t v) := by
  simp only [expval,translate,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem translated_bound (h : D.toLinearMap.IsSymmetric) (hc : Commute (casimir N) D)
    {a c : ℝ} (he : ∀ v, |expval E v| ≤ a*expval (deficit N) v+c*‖v‖^2)
    (v : Space N) (t : ℝ) :
    |expval (translate D E t) v| ≤ a*expval (deficit N) v+c*‖v‖^2 := by
  have hh := he (propagator D t v)
  rwa [←eval_one,←translated_form,←translated_form,←translated_form,translate_unchanged h
    (Commute.one_right D),translate_unchanged h (deficit_commute hc),eval_one] at hh

theorem Harmonic.torque_bound (ha : Harmonic D E) (h : D.toLinearMap.IsSymmetric)
    (hc : Commute (casimir N) D) {a c : ℝ}
    (he : ∀ v, |expval E v| ≤ a*expval (deficit N) v+c*‖v‖^2) (v : Space N) :
    |expval (torque D E) v| ≤ 2*(a*expval (deficit N) v+c*‖v‖^2) := by
  rw [ha.rotate h,eval_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (translated_bound h hc he v _)
    (translated_bound h hc he v _))

theorem absolute_x (hn : 0 < N) (hb : 0 < b)
    (hx : Bounded x b) (hy : Bounded y b) (hz : Bounded z b) (v : Space N) :
    |expval (torque (jx N) (V x y z)) v| ≤
      2 * (b * expval (deficit N) v + penalty b * cost x y z * ‖v‖^2) :=
  (harmonic_x x y z).torque_bound jx_symmetric (spin_invariant N).1
    (absolute hn hb hx hy hz) v

theorem absolute_y (hn : 0 < N) (hb : 0 < b)
    (hx : Bounded x b) (hy : Bounded y b) (hz : Bounded z b) (v : Space N) :
    |expval (torque (jy N) (V x y z)) v| ≤
      2 * (b * expval (deficit N) v + penalty b * cost x y z * ‖v‖^2) :=
  (harmonic_y x y z).torque_bound (transverse_symmetric 1 0) (spin_invariant N).2.1
    (absolute hn hb hx hy hz) v

theorem absolute_z (hn : 0 < N) (hb : 0 < b)
    (hx : Bounded x b) (hy : Bounded y b) (hz : Bounded z b) (v : Space N) :
    |expval (torque (jz N) (V x y z)) v| ≤
      2 * (b * expval (deficit N) v + penalty b * cost x y z * ‖v‖^2) :=
  (harmonic_z x y z).torque_bound (Axial.spin_ladder N).symmetric (spin_invariant N).2.2
    (absolute hn hb hx hy hz) v

end Squeezing.GraphEnergy
