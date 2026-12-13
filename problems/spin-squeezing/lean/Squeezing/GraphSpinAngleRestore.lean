module

public import Squeezing.GraphSpinAngleIdeal
public import Squeezing.GraphSpinAngleAccuracy

@[expose] public section

/-!
# Removing the cutoff in a comparison with the twisting spin
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture GraphEnergy
  GraphDynamics Mixed Velocity GraphCost
open scoped InnerProductSpace
open GibbsSymmetry
variable {p : Parameters} {K T : Op N} {x z : Mat N} {r c : ℝ}
variable {m f : ℕ} {α γ : ℝ} {y : Space N}
local notation "g" => generator K p.J x z
local notation "r₀" => GraphEnergy.cost x x z
local notation "F" => restrict g m
local notation "E" => error x z

theorem error_min (x z : Mat N) : GraphEnergy.cost x x z / Real.sqrt N ≤ error x z :=
  le_add_of_nonneg_left (Sparse.gamma_nonneg _ _)

theorem error_nonneg (x z : Mat N) : 0 ≤ error x z :=
  Sparse.error_nonneg _ (GraphEnergy.cost_pos _ _ _).le

theorem restore (h : Admissible p K x z) (hb : Barrier F m f α γ r)
    (he : (N:ℝ)*escape N f r₀ p.formScale r ≤ E)
    (ht : Commute (casimir N) T) (hz : ‖T‖ ≤ (N:ℝ)/2) (hy : Below 0 y) (hu : ‖y‖ = 1)
    (t : ℝ) :
    ‖(translate g T t-T) y‖ ≤
      ‖T (propagator F t y) - propagator F t (T y)‖ + |t| * E := by
  have he₀ := escape_nonneg N f (GraphEnergy.cost_pos x x z).le p.form_pos.le hb.ratio
  have hv := hb.trajectory h.controlled hy t
  rw [hu,mul_one] at hv
  have h₁ := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg T))
  rw [map_sub,norm_sub_rev] at h₁
  have h₂ := hb.trajectory h.controlled (hy.invariant ht) t
  rw [sub_apply,show translate g T t = conjugate g g T t from rfl,
    conjugate_cancel h.controlled.symm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T (propagator F t y)) _).trans ?_
  have hw := norm_sub_le_norm_sub_add_norm_sub (T (propagator F t y))
    (propagator F t (T y)) (propagator g t (T y))
  have hn := T.le_opNorm y
  rw [hu,mul_one] at hn
  linarith only [h₁,h₂,hw,mul_le_mul_of_nonneg_left he (abs_nonneg t),
    mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg t) he₀),
    mul_le_mul_of_nonneg_left (hn.trans hz) (mul_nonneg (abs_nonneg t) he₀)]

theorem translated (h : Admissible p K x z) (hb : Barrier F m f α γ r)
    (he : (N:ℝ)*escape N f r₀ p.formScale r ≤ E)
    (ht : Commute (casimir N) T) (hz : ‖T‖ ≤ (N:ℝ)/2) (a t : ℝ) :
    ‖(translate (model K p.J a x z) T t-translate (ideal N a) T t) (plusX N)‖ ≤
      ‖T (propagator F t (initial N a t)) - propagator F t (T (initial N a t))‖ +
      |t| * E := by
  rw [model,factor_action (factor_ideal h.exchange.rotation _ _ _ _) (ideal_symmetric N a)]
  exact restore h hb he ht hz (initial_sector N a t) (initial_norm N a t) t

end Squeezing.GraphSpin.Angle
