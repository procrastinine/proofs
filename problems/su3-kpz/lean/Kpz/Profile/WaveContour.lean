module

public import Kpz.Profile.WaveStripKernel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# A norm bound from scalar Cauchy formulas

For every point t inside a disk, consider the function (z−t)⁻¹ on
its boundary. If the Gram kernel of a real curve extends in both
variables, the scalar Cauchy formula applied twice bounds a linear
combination of the curve by the uniform norm of the corresponding
linear combination of these boundary functions.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

namespace StripKernel

variable {c R : ℝ}

abbrev Boundary (c R : ℝ) := C(sphere (c : ℂ) R, ℂ)


lemma point_mem (t : ball c R) : ((t.val : ℝ) : ℂ) ∈ ball (c : ℂ) R := by
  rw [mem_ball_iff_norm, ← ofReal_sub, norm_real]
  exact t.property

lemma pole_ne (t : ball c R) {z : ℂ} (hz : z ∈ sphere (c : ℂ) R) :
    z - t.val ≠ 0 := by
  have h := mem_ball.mp (point_mem t)
  rw [mem_sphere] at hz
  exact sub_ne_zero.mpr fun he => by rw [← he,hz] at h; exact h.false

def pole (t : ball c R) : Boundary c R :=
  ⟨fun z => (z.val - t.val)⁻¹, (continuous_subtype_val.sub continuous_const).inv₀
    fun z => pole_ne t z.property⟩

def contour (c R : ℝ) : (ball c R →₀ ℝ) →ₗ[ℝ] Boundary c R :=
  Finsupp.linearCombination ℝ pole

lemma contour_eval (a : ball c R →₀ ℝ) (z : sphere (c : ℂ) R) :
    contour c R a z = ∑ i ∈ a.support, a i • (z.val - i.val)⁻¹ := by
  simp only [contour, Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply]
  rfl

lemma contour_le (a : ball c R →₀ ℝ) (hr : 0 < R) {g : ℂ → ℂ} {B : ℝ}
    (hg : DifferentiableOn ℂ g (closedBall (c : ℂ) R))
    (hb : ∀ z ∈ sphere (c : ℂ) R, ‖g z‖ ≤ B) :
    ‖∑ i ∈ a.support, a i • g i.val‖ ≤ R * (‖contour c R a‖ * B) := by
  let p : ball c R → ℂ → ℂ := fun i z => a i • ((z - i.val)⁻¹ • g z)
  have hi (i : ball c R) (_ : i ∈ a.support) :
      CircleIntegrable (p i) (c : ℂ) R := by
    apply ContinuousOn.circleIntegrable hr.le
    have h₁ : ContinuousOn (fun z : ℂ => (z-i.val)⁻¹) (sphere (c : ℂ) R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => pole_ne i hz
    exact (continuousOn_const (c := a i)).smul
      (h₁.smul (hg.continuousOn.mono sphere_subset_closedBall))
  have he : (2 * Real.pi * I : ℂ)⁻¹ •
      (∮ z in C((c : ℂ), R), ∑ i ∈ a.support, p i z) =
        ∑ i ∈ a.support, a i • g i.val := by
    rw [circleIntegral.integral_fun_sum hi, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold p
    rw [circleIntegral.integral_smul, smul_comm]
    congr 1
    exact (hg.mono closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (point_mem i)
  rw [← he]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le fun z hz => ?_
  have hh : (∑ i ∈ a.support, p i z) = contour c R a ⟨z,hz⟩ * g z := by
    rw [contour_eval, Finset.sum_mul]
    simp only [p, smul_eq_mul, smul_mul_assoc]
  rw [hh, norm_mul]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (hb z hz) (norm_nonneg _) (norm_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : ℝ → H}

def combination (v : ℝ → H) (c R : ℝ) : (ball c R →₀ ℝ) →ₗ[ℝ] H :=
  Finsupp.linearCombination ℝ (fun t : ball c R => v t.val)

lemma combination_norm (a : ball c R →₀ ℝ) (v : ℝ → H) :
    ‖combination v c R a‖^2 =
      ‖∑ j ∈ a.support, a j • (∑ i ∈ a.support, a i • ⟪v i.val, v j.val⟫_ℂ)‖ := by
  have he : ⟪combination v c R a, combination v c R a⟫_ℂ =
      ∑ j ∈ a.support, a j • (∑ i ∈ a.support, a i • ⟪v i.val, v j.val⟫_ℂ) := by
    simp only [combination, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul,inner_smul_right,sum_inner,Complex.real_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul,inner_smul_left,conj_ofReal,Complex.real_smul]
  rw [← he, inner_self_eq_norm_sq_to_K, norm_pow]
  simp

theorem combination_bound (A : StripKernel (fun u t => ⟪v u,v t⟫_ℂ))
    (c : ℝ) (hr : 0 < R) (hR : R < 1/2) :
    ∃ D : ℝ, ∀ a : ball c R →₀ ℝ, ‖combination v c R a‖ ≤ D * ‖contour c R a‖ := by
  let S := sphere (c : ℂ) R
  have hs : S ⊆ strip := sphere_subset_closedBall.trans (closedBall_subset_strip c hR)
  obtain ⟨B,hb⟩ := ((isCompact_sphere (c : ℂ) R).prod (isCompact_sphere (c : ℂ) R))
    |>.exists_bound_of_continuousOn (A.continuous.mono (Set.prod_mono hs hs))
  refine ⟨R * Real.sqrt |B|,fun a => ?_⟩
  let g : ℂ → ℂ := fun z => ∑ i ∈ a.support, a i • A.K i.val z
  have hd : DifferentiableOn ℂ g (closedBall (c : ℂ) R) :=
    DifferentiableOn.fun_sum fun i _ =>
      ((A.right _ (strip_real i.val)).mono (closedBall_subset_strip c hR)).const_smul (a i)
  have h₁ (z : ℂ) (hz : z ∈ S) : ‖g z‖ ≤ R * (‖contour c R a‖ * |B|) :=
    contour_le a hr ((A.left z (hs hz)).mono (closedBall_subset_strip c hR))
      fun w hw => (hb (w,z) ⟨hw,hz⟩).trans (le_abs_self B)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖combination v c R a‖^2 = ‖∑ j ∈ a.support, a j • g j.val‖ := by
      simp only [combination_norm,g,A.real]
    _ ≤ _ := contour_le a hr hd h₁
    _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (abs_nonneg _)]; ring

end StripKernel
end Kpz.Profile.Cut
