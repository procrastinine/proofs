import Kpz.ThermalDefect.Circle

/-!
# A continuous separately holomorphic function on a bidisk is analytic

The two circle integrals have fixed paths. All dependence on the two
interior points is in the Cauchy kernels on the boundary.
-/

noncomputable section
open Metric Set Filter Topology
open scoped Real Classical

namespace Kpz.ThermalDefect.Cauchy

variable {c w : ℂ} {r : ℝ}

def average (c : ℂ) (r : ℝ) (hr : 0 < r) :=
  (2 * π * Complex.I : ℂ)⁻¹ • integral c r hr

lemma evaluate (hr : 0 < r) (hw : w ∈ ball c r)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (closedBall c r))
    (g : C(↥(sphere c r), ℂ)) (hg : ∀ z, g z = (z.val-w)⁻¹ * F z.val) :
    average c r hr g = F w := by
  rw [average,smul_apply,recover hr hw hd g hg,smul_eq_mul]
  exact inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero]) _

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

def inner (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (c : ℂ) (r : ℝ) (hr : 0 < r) :
    C(X × ↥(sphere c r), ℂ) →L[ℂ] C(X, ℂ) :=
  (ContinuousLinearMap.compLeftContinuous ℂ X (average c r hr)).comp
    ({ toFun := ContinuousMap.curry
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       cont := ContinuousMap.continuous_curry } :
        C(X × ↥(sphere c r), ℂ) →L[ℂ] C(X,C(↥(sphere c r), ℂ)))

def coord (c : ℂ) (r : ℝ) : C(↥(sphere c r), ℂ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def lastCoord (X : Type) [TopologicalSpace X] (c : ℂ) (r : ℝ) :
    C(X × ↥(sphere c r), ℂ) := ⟨fun p => p.2.val,by fun_prop⟩

lemma away (h : w ∈ ball c r) (z : ↥(sphere c r)) : z.val ≠ w := by
  rintro rfl
  exact (mem_ball.mp h).ne (mem_sphere.mp z.property)

lemma inner_apply (hr : 0 < r) (hw : w ∈ ball c r)
    (g : C(X × ↥(sphere c r), ℂ)) (x : X)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (closedBall c r))
    (hg : ∀ z, g (x,z) = F z.val) :
    inner X c r hr (kernel (lastCoord X c r) w * g) x = F w := by
  refine evaluate hr hw hd ((kernel (lastCoord X c r) w * g).curry x) ?_
  intro z
  rw [ContinuousMap.curry_apply,ContinuousMap.mul_apply,kernel_apply
    (p := lastCoord X c r) (fun p => away hw p.2),hg]
  rfl

variable {a b : ℂ} {s : ℝ}

theorem bidisk (hr : 0 < r) (hs : 0 < s) (F : ℂ × ℂ → ℂ)
    (hc : ContinuousOn F (closedBall a r ×ˢ closedBall b s))
    (h₁ : ∀ v ∈ closedBall b s, DifferentiableOn ℂ (fun u => F (u,v)) (closedBall a r))
    (h₂ : ∀ u ∈ closedBall a r, DifferentiableOn ℂ (fun v => F (u,v)) (closedBall b s)) :
    AnalyticAt ℂ F (a,b) := by
  let g : C(↥(sphere a r) × ↥(sphere b s), ℂ) := ⟨fun p => F (p.1.val,p.2.val),
    hc.comp_continuous (f := fun p : ↥(sphere a r) × ↥(sphere b s) => (p.1.val,p.2.val))
      (by fun_prop) (fun x => ⟨sphere_subset_closedBall x.1.property,
        sphere_subset_closedBall x.2.property⟩)⟩
  let G := fun p : ℂ × ℂ => inner ↥(sphere a r) b s hs (kernel (lastCoord ↥(sphere a r) b s) p.2 * g)
  have hy : AnalyticAt ℂ (fun p : ℂ × ℂ => kernel (lastCoord ↥(sphere a r) b s) p.2) (a,b) :=
    (analytic_kernel (p := lastCoord ↥(sphere a r) b s)
      (fun p => away (mem_ball_self hs) p.2)).comp (x:=(a,b)) (f := fun p : ℂ × ℂ => p.2) analyticAt_snd
  have hG : AnalyticAt ℂ G (a,b) :=
    (inner ↥(sphere a r) b s hs).analyticAt _ |>.comp (f := fun p : ℂ × ℂ =>
      kernel (lastCoord ↥(sphere a r) b s) p.2 * g) (hy.fun_mul analyticAt_const)
  have hx : AnalyticAt ℂ (fun p : ℂ × ℂ => kernel (coord a r) p.1) (a,b) :=
    (analytic_kernel (p := coord a r) (away (mem_ball_self hr))).comp (x:=(a,b)) (f := fun p : ℂ × ℂ => p.1)
      analyticAt_fst
  let Z := fun p : ℂ × ℂ => kernel (coord a r) p.1 * G p
  have hZ : AnalyticAt ℂ Z (a,b) := hx.fun_mul hG
  refine ((average a r hr).analyticAt _ |>.comp (f := Z) hZ).congr ?_
  filter_upwards [prod_mem_nhds (ball_mem_nhds a hr) (ball_mem_nhds b hs)] with p hp
  refine evaluate hr hp.1 (h₁ _ (ball_subset_closedBall hp.2)) (Z p) ?_
  intro z
  change (kernel (coord a r) p.1 * G p) z = _
  rw [ContinuousMap.mul_apply,kernel_apply (p:=coord a r) (away hp.1)]
  exact congrArg ((z.val - p.1)⁻¹ * ·)
    (inner_apply hs hp.2 g z (h₂ _ (sphere_subset_closedBall z.property)) (fun _ => rfl))

end Kpz.ThermalDefect.Cauchy
