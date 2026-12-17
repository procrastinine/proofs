module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Strict convexity of the static cut response

The potential is the first spatial moment of the equilibrium covariance
across a cut. Its Hessian is needed only at the product trace. We work
over an arbitrary real vector space of flows, so all arguments apply to
finitely supported coefficient sequences without a norm on the full
hierarchy.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace Kpz.ThermalHierarchy

theorem tangent {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f) {x : ℝ}
    (hd : DifferentiableAt ℝ f x) (t : ℝ) :
    f x + deriv f x * (t - x) ≤ f t := by
  rcases lt_trichotomy x t with h|h|h
  · have h₁ := hc.deriv_le_slope (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at h₁
    linarith
  · simp [h]
  · have h₁ := hc.slope_le_deriv (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at h₁
    linarith

private theorem bounded_deriv {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) {a b : ℝ} (h : ∀ t, f t ≤ b + a*t) :
    deriv f = fun _ => a := by
  funext x
  by_contra hne
  let y := (b + 1 - f x + deriv f x * x) / (deriv f x - a)
  have hy : (deriv f x - a) * y = b + 1 - f x + deriv f x * x :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr hne)
  linarith [(tangent hc (hd x) y).trans (h y)]

private theorem affine_of_deriv {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) {a : ℝ} (h : deriv f = fun _ => a) (t : ℝ) :
    f t = f 0 + a*t := by
  have h₁ := tangent hc (hd 0) t
  have h₂ := tangent hc (hd t) 0
  rw [h] at h₁ h₂
  linarith

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The three analytic inputs to the strict convexity argument. The
origin denotes the product trace and d is any nonzero finite flow. -/
structure CutPotential (M : E → ℝ) : Prop where
  zero : M 0 = 0
  convex : ConvexOn ℝ univ M
  analytic : ∀ x d : E, AnalyticOnNhd ℝ (fun t : ℝ => M (x + t • d)) univ
  curvature : ∀ d : E, d ≠ 0 → 0 < deriv (deriv fun t : ℝ => M (t • d)) 0

namespace CutPotential

variable {M : E → ℝ} (h : CutPotential M) {d : E}

include h

theorem line (x d : E) : ConvexOn ℝ univ (fun t : ℝ => M (x + t • d)) := by
  refine ⟨convex_univ,?_⟩
  intro t _ u _ a b ha hb hab
  have eq : x + (a • t + b • u) • d = a • (x + t • d) + b • (x + u • d) := by
    simp only [smul_eq_mul,smul_add,smul_smul]
    rw [add_add_add_comm,← add_smul,hab,one_smul,← add_smul]
  simp only
  rw [eq]
  exact h.convex.2 (mem_univ _) (mem_univ _) ha hb hab

theorem ray (d : E) : ConvexOn ℝ univ (fun t : ℝ => M (t • d)) := by
  simpa using h.line 0 d

theorem line_diff (x d : E) : Differentiable ℝ (fun t : ℝ => M (x + t • d)) :=
  fun t => (h.analytic x d t (mem_univ _)).differentiableAt

theorem ray_analytic (d : E) : AnalyticOnNhd ℝ (fun t : ℝ => M (t • d)) univ := by
  simpa using h.analytic 0 d

theorem ray_diff (d : E) : Differentiable ℝ (fun t : ℝ => M (t • d)) :=
  fun t => (h.ray_analytic d t (mem_univ _)).differentiableAt

/-- An affine line anywhere would give an affine upper bound on the
parallel line through the origin, by the midpoint inequality. -/
theorem not_affine (hd : d ≠ 0) (x : E) (a : ℝ) :
    deriv (fun t : ℝ => M (x + t • d)) ≠ (fun _ => a) := by
  intro he
  have hb (t : ℝ) : M (t • d) ≤ (M (-x) + M x)/2 + a*t := by
    have ha := affine_of_deriv (h.line x d) (h.line_diff x d) he (2*t)
    simp only [zero_smul, add_zero] at ha
    have hx := h.convex.2 (mem_univ (-x)) (mem_univ (x + (2*t) • d))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show (1/2 : ℝ) • (-x) + (1/2 : ℝ) • (x + (2*t) • d) = t • d by module,
      smul_eq_mul, smul_eq_mul] at hx
    linarith
  have hc := h.curvature d hd
  rw [bounded_deriv (h.ray d) (h.ray_diff d) hb] at hc
  simp at hc

theorem line_strict (hd : d ≠ 0) (x : E) :
    StrictConvexOn ℝ univ (fun t : ℝ => M (x + t • d)) := by
  let f := fun t : ℝ => M (x + t • d)
  have hmono : Monotone (deriv f) :=
    fun _ _ hst => (h.line x d).monotoneOn_deriv (fun t _ => h.line_diff x d t)
      (mem_univ _) (mem_univ _) hst
  have hstrict : StrictMono (deriv f) := by
    intro s t hst
    refine (hmono hst.le).lt_of_ne ?_
    intro he
    apply h.not_affine hd x (deriv f s)
    apply (h.analytic x d).deriv.eq_of_eventuallyEq analyticOnNhd_const (z₀ := (s+t)/2)
    filter_upwards [Ioo_mem_nhds (by linarith : s < (s+t)/2)
      (by linarith : (s+t)/2 < t)] with r hr
    exact le_antisymm ((hmono hr.2.le).trans he.ge) (hmono hr.1.le)
  exact StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (h.line_diff x d).continuous.continuousOn (hstrict.strictMonoOn _)

theorem ray_strict (hd : d ≠ 0) :
    StrictConvexOn ℝ univ (fun t : ℝ => M (t • d)) := by
  simpa using h.line_strict hd 0

theorem strict : StrictConvexOn ℝ univ M := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  have h₁ := (h.line_strict (sub_ne_zero.mpr hxy.symm) x).2
    (mem_univ (0:ℝ)) (mem_univ 1) zero_ne_one ha hb hab
  have eq : x + b • (y - x) = a • x + b • y := by
    rw [show a = 1 - b by linarith]
    module
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel, eq] using h₁

end CutPotential

end Kpz.ThermalHierarchy
