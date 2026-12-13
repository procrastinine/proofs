import Kpz.Profile.WaveSegmentCircle

/-!
# Removing the exterior part of an interchange
-/

noncomputable section

open MeasureTheory Filter Matrix Real Metric Set
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Contour

variable {R : ℝ} {u z : ℂ} {g f : ℂ → ℂ}


lemma radius_ne (hp : 0 < R) (hz : z ∈ sphere 0 R) : z ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne hp.ne')

lemma outside_continuous (hg : Differentiable ℂ g) (hp : 0 < R) :
    ContinuousOn (fun z : ℂ => g z⁻¹) (sphere 0 R) := by
  intro z hz
  exact ((hg.continuous.continuousAt).comp
    (continuousAt_id.inv₀ (radius_ne hp hz))).continuousWithinAt

lemma weighted (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hu : ‖u‖ < R) :
    circleAverage (fun z => kernel u z * (f z - g z⁻¹)) 0 R = f u - g 0 := by
  have hp : 0 < R := (norm_nonneg _).trans_lt hu
  have hc := kernel_continuous hu
  have hi := (hc.mul hf.continuous.continuousOn).circleIntegrable hp.le
  have hj := (hc.mul (outside_continuous hg hp)).circleIntegrable hp.le
  change CircleIntegrable (fun z => kernel u z * f z) 0 R at hi
  change CircleIntegrable (fun z => kernel u z * g z⁻¹) 0 R at hj
  simp_rw [mul_sub]
  rw [circleAverage_fun_sub hi hj,inside hf hu,exterior hg hu]

lemma project (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h₁ : 1 < R) (hu : ‖u‖ < R) {D : ℂ → ℂ}
    (hd : ∀ z, ‖z‖ = R → f z - g z⁻¹ = D z) :
    f u - f (-1) = circleAverage (fun z => subtraction u z * D z) 0 R := by
  have h₀ : ‖(-1:ℂ)‖ < R := by simpa
  have hp : 0 < R := (norm_nonneg _).trans_lt hu
  have hc := (hf.continuous.continuousOn (s:=sphere 0 R)).sub (outside_continuous hg hp)
  have ht := ((kernel_continuous hu).mul hc).circleIntegrable hp.le
  have hs := ((kernel_continuous h₀).mul hc).circleIntegrable hp.le
  change CircleIntegrable (fun z => kernel u z * (f z - g z⁻¹)) 0 R at ht
  change CircleIntegrable (fun z => kernel (-1) z * (f z - g z⁻¹)) 0 R at hs
  calc
    _ = (f u - g 0) - (f (-1) - g 0) := by ring
    _ = _ := by
      rw [← weighted hf hg hu,← weighted hf hg h₀,← circleAverage_fun_sub ht hs]
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hp,mem_sphere_zero_iff_norm] at hz
      dsimp only
      rw [subtraction,sub_mul,hd z hz]

lemma evaluate {w : ℂ} (hu : ‖u‖ < R) (h₁ : 1 < R) (hz : ‖z‖ = R) :
    subtraction u z * ((1+z) * w) = (1+u) * kernel u z * w := by
  have hh : z-u ≠ 0 := excludes hu (mem_sphere_zero_iff_norm.mpr hz)
  have he : z-(-1) ≠ 0 := excludes (show ‖(-1:ℂ)‖ < R by simpa) (mem_sphere_zero_iff_norm.mpr hz)
  unfold subtraction kernel
  field_simp
  ring

lemma kernel_bound (hu : 2*‖u‖ ≤ R) (hz : ‖z‖ = R) (hp : 0 < R) :
    ‖kernel u z‖ ≤ 2 := by
  have hv : R ≤ 2*‖z-u‖ := by linarith [norm_sub_norm_le z u]
  rw [kernel,norm_div,hz]
  exact (div_le_iff₀ (by linarith)).mpr hv

lemma coarse {C : ℝ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h₁ : 2 ≤ R) (hu : 2*‖u‖ ≤ R)
    (hd : ∀ z, ‖z‖ = R → ‖f z - g z⁻¹‖ ≤ C) :
    ‖f u - f (-1)‖ ≤ 4*C := by
  have hp : 0 < R := by linarith
  have h₀ : ‖(-1:ℂ)‖ < R := by simpa using (show 1 < R by linarith)
  have hu' : ‖u‖ < R := by linarith
  have hc := (kernel_continuous hu').sub (kernel_continuous h₀)
  have hh := (hf.continuous.continuousOn (s:=sphere 0 R)).sub (outside_continuous hg hp)
  rw [project hf hg (by linarith) hu' (D:=fun z => f z-g z⁻¹) (fun _ _ => rfl)]
  refine norm_circleAverage_le_circleAverage_norm.trans
    (circleAverage_mono_on_of_le_circle ((hc.mul hh).norm.circleIntegrable hp.le) ?_)
  intro z hz
  rw [abs_of_pos hp,mem_sphere_zero_iff_norm] at hz
  rw [norm_mul]
  apply mul_le_mul _ (hd _ hz) (norm_nonneg _) (by norm_num)
  have h₂ : 2*‖(-1:ℂ)‖ ≤ R := by simpa
  exact (norm_sub_le _ _).trans ((add_le_add (kernel_bound hu hz hp)
    (kernel_bound h₂ hz hp)).trans (by norm_num))

end Kpz.Profile.UniformColour.Certificate.Square.Contour
