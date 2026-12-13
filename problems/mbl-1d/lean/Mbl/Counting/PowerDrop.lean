module

public import Mbl.Counting.Escape.Sliding
public import Mbl.Counting.Escape.ProjectionIntegral
public import Mbl.Counting.ScaleDecayAngle

/-!
# Change of the short average and dyadic loss

The amount lost by doubling the averaging interval is exactly one
quarter of the squared distance between the consecutive averages.
The identity holds before and after integrating over twists.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.PowerDrop

open Mbl.Limits MeasureTheory ScaleDecay
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem iterate (D : Dynamics E) (x : E) (t : ℝ) (m : ℕ) :
    ‖D.U (m*t) x - x‖ ≤ (m:ℝ) * ‖D.U t x - x‖ := by
  induction m with
  | zero => simp [D.zero]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,D.add,add_mul,one_mul]
    have he := dist_triangle (D.U (m*t) (D.U t x)) (D.U (m*t) x) x
    rw [(D.U (m*t)).isometry.dist_eq] at he
    simp only [dist_eq_norm] at he
    exact he.trans ((add_le_add le_rfl ih).trans_eq (add_comm _ _))

variable [CompleteSpace E]

theorem double (D : Dynamics E) (x : E) (t : ℝ) :
    D.mean 0 t x + D.U t (D.mean 0 t x) = (2:ℝ) • D.mean 0 (2*t) x := by
  rw [← Escape.translate_mean, two_mul,Dynamics.mean,Dynamics.mean,Dynamics.mean,
    sub_zero,add_sub_cancel_left,sub_zero,← smul_add,
    intervalIntegral.integral_add_adjacent_intervals
      ((D.continuous x).intervalIntegrable _ _) ((D.continuous x).intervalIntegrable _ _),
    smul_smul]
  rw [← two_mul,mul_inv_rev]
  congr 1
  ring

theorem loss (D : Dynamics E) (x : E) (t : ℝ) :
    ‖D.U t (D.mean 0 t x) - D.mean 0 t x‖^2 =
      4 * (‖D.mean 0 t x‖^2 - ‖D.mean 0 (2*t) x‖^2) := by
  have h := parallelogram_law_with_norm ℂ (D.mean 0 t x) (D.U t (D.mean 0 t x))
  rw [double, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    norm_sub_rev, LinearIsometryEquiv.norm_map] at h
  nlinarith

/-- Replacing a short window by a fixed integer number of its
translates loses at most the square of that integer in the bound. -/
theorem defect (D : Dynamics E) (x : E) (t : ℝ) (m : ℕ) :
    ‖D.U (m*t) (D.mean 0 t x) - D.mean 0 t x‖^2 ≤
      4 * (m:ℝ)^2 * (‖D.mean 0 t x‖^2 - ‖D.mean 0 (2*t) x‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (iterate D (D.mean 0 t x) t m) 2).trans
  rw [mul_pow,loss]
  exact le_of_eq (by ring)

variable (U : ℝ → Dynamics E) (x : E)

/-- Triangular return integrated over the two-sided exponential law. -/
def weight (t : ℝ) := ∫ a, ‖(U a).mean 0 t x‖^2 ∂angle

variable {U x} (hx : ‖x‖ = 1)
    (hm : ∀ t, Measurable (fun a => (U a).autocorrelation x t))

include hx hm in
theorem step {t : ℝ} (ht : 0 < t) :
    (∫ a, ‖(U a).U t ((U a).mean 0 t x) - (U a).mean 0 t x‖^2 ∂angle) =
      4 * (weight U x t - weight U x (2*t)) := by
  simp_rw [loss]
  rw [integral_const_mul,integral_sub (Escape.orbit_mean_integrable hx hm ht)
    (Escape.orbit_mean_integrable hx hm (by positivity : 0 < 2*t))]
  rfl

include hx hm in
theorem mono {t : ℝ} (ht : 0 < t) : weight U x (2*t) ≤ weight U x t := by
  have h := step hx hm ht
  have hi : 0 ≤ ∫ a, ‖(U a).U t ((U a).mean 0 t x) - (U a).mean 0 t x‖^2 ∂angle :=
    integral_nonneg (fun _ => sq_nonneg _)
  linarith

/-- An upper bound on the squared error at a fixed integer multiple
of the window duration. The name lossBound refers to the pointwise estimate
obtained from the change in squared norm on doubling the window. -/
def lossBound (U : ℝ → Dynamics E) (x : E) (t : ℝ) (m : ℕ) (a : ℝ) :=
  4 * (m:ℝ)^2 * (‖(U a).mean 0 t x‖^2 - ‖(U a).mean 0 (2*t) x‖^2)

theorem lossBound_nonneg (U : ℝ → Dynamics E) (x : E) (t : ℝ) (m : ℕ) (a : ℝ) :
    0 ≤ lossBound U x t m a :=
  (sq_nonneg _).trans (defect (U a) x t m)

include hx hm in
theorem integrable_lossBound {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Integrable (lossBound U x t m) angle :=
  ((Escape.orbit_mean_integrable hx hm ht).sub
    (Escape.orbit_mean_integrable hx hm (by positivity : 0 < 2*t))).const_mul _

include hx hm in
theorem integrated_loss {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∫ a, lossBound U x t m a ∂angle) =
      4 * (m:ℝ)^2 * (weight U x t - weight U x (2*t)) := by
  simp only [lossBound]
  rw [integral_const_mul,integral_sub (Escape.orbit_mean_integrable hx hm ht)
    (Escape.orbit_mean_integrable hx hm (by positivity : 0 < 2*t))]
  rfl

include hx hm in
/-- The losses at a pair of angles have a common bound even though the
density of the angle is not translation invariant. -/
theorem pair {t h : ℝ} (ht : 0 < t) (m : ℕ) (hh : |h| ≤ 1) :
    (∫ a, lossBound U x t m (a+h) + lossBound U x t m a ∂angle) ≤
      16 * (m:ℝ)^2 * (weight U x t - weight U x (2*t)) := by
  have hi := integrable_lossBound hx hm ht m
  have he := angle_shift_le hi (lossBound_nonneg _ _ _ _) hh
  rw [integral_add (integrable_shift hi hh) hi]
  rw [integrated_loss hx hm ht m] at he ⊢
  linarith

include hx hm in
theorem weight_bounds {t : ℝ} (ht : 0 < t) : weight U x t ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  have h (a) : ‖(U a).mean 0 t x‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (((U a).mean_bound ht x).trans_eq hx)
  have he := integral_mono (Escape.orbit_mean_integrable (μ := angle) hx hm ht)
    (integrable_const (1:ℝ)) h
  unfold weight
  simpa only [integral_const,probReal_univ,one_smul] using he

end Mbl.Counting.PowerDrop

