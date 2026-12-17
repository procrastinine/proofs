import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-!
# The Cauchy kernel as a function with values in a Banach algebra

We integrate the boundary values of a function on a circle. A single
continuous linear functional suffices for all evaluation points in its interior.
-/

noncomputable section
open Metric Set Filter Topology
open scoped Real Classical

namespace Kpz.ThermalDefect.Cauchy

variable {c w : ℂ} {r : ℝ}

def extend (f : C(↥(sphere c r), ℂ)) (z : ℂ) := if h : z ∈ sphere c r then f ⟨z,h⟩ else 0

lemma extend_apply (f : C(↥(sphere c r), ℂ)) {z : ℂ} (hz : z ∈ sphere c r) :
    extend f z = f ⟨z,hz⟩ := dite_eq_left hz

lemma continuous_extend (f : C(↥(sphere c r), ℂ)) :
    ContinuousOn (extend f) (sphere c r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr (fun x => (extend_apply f x.property).symm)

def integral (c : ℂ) (r : ℝ) (hr : 0 < r) : C(↥(sphere c r), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∮ z in C(c,r), extend f z
      map_add' := by
        intro f g
        refine (circleIntegral.integral_congr hr.le ?_).trans
          (circleIntegral.integral_add (ContinuousOn.circleIntegrable hr.le (continuous_extend f))
            (ContinuousOn.circleIntegrable hr.le (continuous_extend g)))
        intro z hz
        simp only [extend_apply _ hz,ContinuousMap.add_apply]
      map_smul' := by
        intro a f
        refine (circleIntegral.integral_congr hr.le ?_).trans
          (circleIntegral.integral_smul a (extend f) c r)
        intro z hz
        simp only [extend_apply _ hz,ContinuousMap.smul_apply] }
    (2 * π * r) (by
      intro f
      apply circleIntegral.norm_integral_le_of_norm_le_const hr.le
      intro z hz
      rw [extend_apply f hz]
      exact f.norm_coe_le_norm _)

lemma recover (hr : 0 < r) (hw : w ∈ ball c r)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (closedBall c r))
    (g : C(↥(sphere c r), ℂ)) (hg : ∀ z, g z = (z.val-w)⁻¹ * F z.val) :
    integral c r hr g = (2 * π * Complex.I : ℂ) * F w := by
  refine (circleIntegral.integral_congr hr.le ?_).trans (hd.circleIntegral_sub_inv_smul hw)
  intro z hz
  rw [extend_apply g hz,hg]
  rfl

section

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def kernel (p : C(X,ℂ)) (u : ℂ) : C(X,ℂ) := Ring.inverse (p - u • (1 : C(X,ℂ)))

omit [CompactSpace X] in
lemma kernel_apply {p : C(X,ℂ)} (h : ∀ x, p x ≠ w) (x : X) :
    kernel p w x = (p x - w)⁻¹ := by
  have hi : IsUnit (p - w • (1 : C(X,ℂ))) := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    simpa using fun y => sub_ne_zero.mpr (h y)
  have he := congrArg (fun f : C(X,ℂ) => f x) (Ring.inverse_mul_cancel _ hi)
  apply eq_inv_of_mul_eq_one_left
  simpa [kernel] using he

lemma analytic_kernel {p : C(X,ℂ)} (h : ∀ x, p x ≠ w) :
    AnalyticAt ℂ (kernel p) w := by
  have hi : IsUnit (p - w • (1 : C(X,ℂ))) := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    simpa using fun y => sub_ne_zero.mpr (h y)
  have ha : AnalyticAt ℂ (fun u : ℂ => p - u • (1 : C(X,ℂ))) w :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  exact (analyticAt_inverse (𝕜:=ℂ) hi.unit).comp (f := fun u : ℂ => p - u • 1) ha

end

end Kpz.ThermalDefect.Cauchy
