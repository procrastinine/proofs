import Kpz.YangianCorrected.RegisterApproximation

/-!
# Uniform size and normalization of the analytic interval matrices
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

variable [Nonempty α] {p : ℕ} {D : ℝ} {U : ℂ → PairM (SymIdx 2 s) α}

lemma trial_uniform
    (h : Doublet.Controlled (coefficients M s) label (Doublet.order p s) D (Real.sqrt s))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖trial M p s z - 1‖ ≤ Real.exp (4*D*‖z‖)-1 := by
  have he : contraction α s 1 = 1 := (corner α s).one
  rw [trial,← he,← map_sub]
  refine ((contraction α s).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) contraction_le).trans (h.uniform hz)

namespace Approximation

variable (h : Approximation M p s D U)
include h

lemma trial_norm {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖trial M p s z - 1‖ ≤ Real.exp (4*D*‖z‖)-1 := by
  exact trial_uniform h.controlled hz

theorem initial : U 0 = 1 := by
  have ht := Jet.fusion h.controlled.size (contraction α s)
    (coefficients M s) label (le_refl (Doublet.order p s))
  have he : trial M p s 0 = 1 := by
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by simpa using h.trial_norm (z:=0) (by simp))
  exact (h.formal.initial.trans ht.initial.symm).trans he

theorem growth {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖U z - 1‖ ≤ error p s D + (Real.exp (4*D*‖z‖)-1) :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h.close z hz) (h.trial_norm (hz.trans (by norm_num))))

theorem on_disc {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖U z‖ ≤ error p s D + Real.exp (4*D*‖z‖) := by
  refine (norm_le_norm_sub_add (U z) 1).trans ?_
  rw [norm_one]
  linarith only [h.growth hz]


open Metric

theorem linear_growth {z : ℂ} (hz : ‖z‖ < 1/2) :
    ‖U z - 1‖ ≤ 2*(error p s D + Real.exp (4*D))*‖z‖ := by
  have hm : Set.MapsTo U (ball 0 (1/2)) (closedBall (U 0) (error p s D + Real.exp (4*D))) := by
    intro w hw
    rw [mem_ball,dist_zero_right] at hw
    rw [mem_closedBall,dist_eq_norm_sub,h.initial]
    refine (h.growth hw.le).trans (add_le_add le_rfl ?_)
    refine (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_)
    have hd := zero_le_one.trans h.controlled.constant
    exact mul_le_of_le_one_right (by positivity) (hw.le.trans (by norm_num))
  have hi : z ∈ ball (0:ℂ) (1/2) := by rw [mem_ball,dist_zero_right];exact hz
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.differentiable hm hi
  rw [dist_zero_right,dist_eq_norm_sub,h.initial] at he
  exact he.trans_eq (by ring)

theorem exponential {z : ℂ} (hz : ‖z‖ < 1/2) :
    ‖U z‖ ≤ Real.exp ((2*(error p 1 D + Real.exp (4*D)))*‖z‖) := by
  refine (norm_le_norm_sub_add (U z) 1).trans ?_
  rw [norm_one]
  refine le_trans (add_le_add (h.linear_growth hz) le_rfl) ?_
  refine le_trans (add_le_add ?_ le_rfl) (Real.add_one_le_exp _)
  have hs : (1:ℝ) ≤ s := by exact_mod_cast h.controlled.size
  unfold error
  rw [Nat.cast_one,one_pow,div_one]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_self (by positivity) (one_le_pow₀ hs)) le_rfl)
    (by norm_num)) (norm_nonneg _)

end Approximation
end Kpz.Yangian.Corrected.Symmetric
