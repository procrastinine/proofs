module

public import Squeezing.MixedNoiseRotation
public import Squeezing.MixedNoiseBinomial
public import Squeezing.MixedGaussianProjected

@[expose] public section

/-!
# Averaging one common Gaussian angle

We integrate the density operator so every measurement uses the same
mixed state. Reflection symmetry and two Fourier coefficients of the
angle distribution suffice for the first and second moments.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange FieldRotation Mixed MeasureTheory ProbabilityTheory
open scoped NNReal

variable {N n : ℕ} {w : Config (n+2) → ℝ} {p : ℝ}

/-- The same angle is applied at all sites. The parameter is its variance. -/
def common (d : ℝ≥0) (ρ : Op N) : Op N :=
  ∫ θ, evolve (rot θ) ρ ∂gaussianReal 0 d

theorem uniform_rotation (N : ℕ) (θ : ℝ) :
    (rot θ : Op N) = rotation 1 (fun _ => -θ) := by
  rw [rot,rotation]
  congr 1
  funext x
  rw [FieldRotation.phase,Mixed.phase,ChainPhase.z_sum,SpinBath.bathCharge,coupling,
    ←Finset.sum_div,←Finset.sum_mul]
  unfold ThermalQuench.sgn
  push_cast
  ring_nf

theorem rotation_continuous (ρ : Op N) : Continuous (fun θ => evolve (rot θ) ρ) := by
  have hu : Continuous (rot (N:=N)) := by
    rw [show rot (N:=N) = _ from funext (uniform_rotation N)]
    fun_prop
  exact (hu.mul (continuous_const (y:=ρ))).mul
    (ContinuousLinearMap.adjoint.continuous.comp hu)

theorem rotation_integrable (ρ : Op N) (d : ℝ≥0) :
    Integrable (fun θ => evolve (rot θ) ρ) (gaussianReal 0 d) := by
  refine Integrable.of_bound (rotation_continuous ρ).aestronglyMeasurable
    ‖ρ‖ (Filter.Eventually.of_forall fun θ => ?_)
  have hu : ‖(rot θ : Op N)‖ ≤ 1 := by
    rw [uniform_rotation]
    exact diagonal_norm _ _ zero_le_one (fun _ => (phase_norm _ _ _).le)
  have hs : ‖star (rot θ : Op N)‖ = ‖(rot θ : Op N)‖ :=
    ContinuousLinearMap.adjoint.norm_map _
  rw [evolve]
  apply (norm_mul_le _ _).trans
  rw [hs]
  apply (mul_le_of_le_one_right (norm_nonneg _) hu).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

def readoutC (A : Op N) : Op N →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun ρ => Conjecture.basisTrace (ρ*A)
    map_add' := by
      intro ρ τ
      rw [add_mul,GibbsSymmetry.trace_add]
    map_smul' := by
      intro c ρ
      rw [GibbsSymmetry.scalar_mul,GibbsSymmetry.trace_smul]
      rfl }

def readout (A : Op N) : Op N →L[ℝ] ℝ :=
  Complex.reCLM.comp ((readoutC A).restrictScalars ℝ)

theorem integrate_mean (ρ A : Op N) (d : ℝ≥0) :
    mean (common d ρ) A = ∫ θ, mean (evolve (rot θ) ρ) A ∂gaussianReal 0 d :=
  ((readout A).integral_comp_comm (rotation_integrable ρ d)).symm

theorem paired (ρ A : Op N) (d : ℝ≥0) :
    2 * mean (common d ρ) A = ∫ θ, mean (evolve (rot θ) ρ) A +
      mean (evolve (rot (-θ)) ρ) A ∂gaussianReal 0 d := by
  let f := fun θ => mean (evolve (rot θ) ρ) A
  have hi : Integrable f (gaussianReal 0 d) :=
    (readout A).integrable_comp (rotation_integrable ρ d)
  have hp : MeasurePreserving (fun θ : ℝ => -θ) (gaussianReal 0 d) (gaussianReal 0 d) :=
    ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩
  have hi' := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ θ, f (-θ) ∂gaussianReal 0 d) = ∫ θ, f θ ∂gaussianReal 0 d := by
    have h : AEStronglyMeasurable f (Measure.map (fun t : ℝ => -t) (gaussianReal 0 d)) :=
      hp.map_eq.symm ▸ hi.aestronglyMeasurable
    rw [←integral_map hp.measurable.aemeasurable h,hp.map_eq]
  rw [integrate_mean,two_mul]
  change (∫ θ, f θ ∂gaussianReal 0 d) + (∫ θ, f θ ∂gaussianReal 0 d) =
    ∫ θ, f θ + (f ∘ fun t : ℝ => -t) θ ∂gaussianReal 0 d
  rw [integral_add hi hi']
  exact congrArg (_+·) he.symm

theorem integral_cos (a : ℝ) (d : ℝ≥0) :
    (∫ θ, Real.cos (a*θ) ∂gaussianReal 0 d) = Real.exp (-(d:ℝ)*a^2/2) := by
  have hi : Integrable (fun θ : ℝ => Complex.exp (((a*θ:ℝ):ℂ)*Complex.I))
      (gaussianReal 0 d) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall fun θ => (Complex.norm_exp_ofReal_mul_I _).le
  have hh := (gaussian_damping a d).1
  rw [charFun_apply_real] at hh
  simp_rw [←Complex.exp_ofReal_mul_I_re,Complex.ofReal_mul]
  have hr := integral_re hi
  simp only [RCLike.re_to_complex,Complex.ofReal_mul,hh,Complex.ofReal_re] at hr
  exact hr

theorem integrate_trig (a b c : ℝ) (d : ℝ≥0) :
    (∫ θ, a+b*Real.cos θ+c*Real.cos (2*θ) ∂gaussianReal 0 d) =
      a + b*attenuation d + c*Real.exp (-(2*(d:ℝ))) := by
  have hi (k : ℝ) : Integrable (fun θ => Real.cos (k*θ)) (gaussianReal 0 d) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall fun θ => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (k*θ)
  have h₁ := hi 1
  have hc := integral_cos 1 d
  simp only [one_mul,one_pow,mul_one] at hc h₁
  have ha : Integrable (fun θ => a + b*Real.cos θ) (gaussianReal 0 d) :=
    (integrable_const a).add (h₁.const_mul b)
  rw [integral_add ha ((hi 2).const_mul c),
    integral_add (integrable_const a) (h₁.const_mul b),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_const_mul,hc,integral_cos,attenuation,
    show -(d:ℝ)*2^2/2 = -(2*(d:ℝ)) by ring]

end Squeezing.MixedNoise
