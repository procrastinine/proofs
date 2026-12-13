import Kpz.Profile.ScatterCdfFourier
import Kpz.Profile.WaveStepResolution

/-!
# Averaging the spatial density

The variance of a charge step is the cosine primitive of the spatial
response. Every averaged window therefore equals the inverse cosine
transform at a point no farther than twice the aperture. This
identity turns a uniform continuity estimate into an error bound
for every spatial average at once.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Kpz.Profile.Step
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}
  {μ : ProbabilityMeasure ℝ} {a x : ℝ}

lemma primitive_variance (he : Function.Even G) (hi : Integrable G) (x : ℝ) :
    IntegrableOn (Cosine.integrand (response G) x) (Ioi 0) ∧
    variance G x = Cosine.primitive (response G) x := by
  have h₁ := fractionalKernel_dilate (by norm_num : (0:ℝ)<1) (by norm_num) x
  have h₂ : IntegrableOn (fun t => cos (x*t)*G t) (Ioi 0) :=
    (hi.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun t => by rw [Real.norm_eq_abs];exact abs_cos_le_one _)).integrableOn
  have hr : Cosine.integrand (response G) x =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (1-cos (t*x))*weight 1 t + cos (x*t)*G t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Cosine.integrand,response,weight,abs_of_pos ht',show (-1-1:ℝ) = -2 by norm_num,
      Real.rpow_neg ht'.le,Real.rpow_two,mul_comm x t]
    field_simp
    ring
  refine ⟨(h₁.1.add h₂).congr hr.symm,?_⟩
  rw [variance,gamma_half he,Cosine.primitive,integral_congr_ae hr,integral_add h₁.1 h₂,h₁.2,
    Real.rpow_one,momentNormalizer_one]
  field_simp

theorem variance_slope (hc : Continuous G) (he : Function.Even G) (hi : Integrable G)
    (hF : IntegrableOn (response G) (Ioi 0)) (x : ℝ) :
    HasDerivAt (variance G) (Cosine.slope (response G) x) x := by
  have h : variance G = Cosine.primitive (response G) :=
    funext fun y => (primitive_variance he hi y).2
  rw [h]
  exact Cosine.primitive_derivative (by unfold response;fun_prop) hF (primitive_variance he hi x).1

private lemma twice_mean_value {g f F : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (f z) z) (hf : ∀ z, HasDerivAt f (2*F z) z)
    (ha : 0 < a) (x : ℝ) :
    ∃ z, |z-x| ≤ 2*a ∧
      (g (x+2*a)-g (x+a)-(g x-g (x-a)))/(4*a^2) = F z := by
  let A := fun z => g (z+2*a)-g z
  let B := fun z => f (z+2*a)-f z
  have hA (z : ℝ) : HasDerivAt A (B z) z := by
    exact ((hg (z+2*a)).comp_add_const z (2*a)).sub (hg z)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope A B (show x-a < x by linarith)
    (continuous_iff_continuousAt.mpr (fun z => (hA z).continuousAt)).continuousOn
    (fun z _ => hA z)
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f (fun z => 2*F z) (show y < y+2*a by linarith)
    (continuous_iff_continuousAt.mpr (fun z => (hf z).continuousAt)).continuousOn
    (fun z _ => hf z)
  refine ⟨z,abs_le.mpr (by constructor <;> linarith [hz.1,hz.2,hy.1,hy.2]),?_⟩
  change 2*F z = B y/(y+2*a-y) at hz'
  rw [hy'] at hz'
  unfold A at hz'
  rw [show x-a+2*a=x+a by ring,show x-(x-a)=a by ring,show y+2*a-y=2*a by ring] at hz'
  field_simp at hz' ⊢
  linarith

theorem expectedWindow_density (hc : Continuous G) (he : Function.Even G) (hi : Integrable G)
    (hF : IntegrableOn (response G) (Ioi 0)) (ha : 0 < a) (x : ℝ) :
    ∃ z, |z-x| ≤ 2*a ∧ expectedWindow G a x = Cosine.density (response G) z :=
  twice_mean_value (variance_slope hc he hi hF) (Cosine.slope_derivative
    (by unfold response;fun_prop) hF) ha x

end Kpz.Profile.Step
