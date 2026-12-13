module

public import Squeezing.MixedDiffusive
public import Squeezing.MixedNoiseAsymptotics

@[expose] public section

/-!
# Noise after predicting a transverse spin from the charge
-/

noncomputable section
namespace Squeezing.PairNoise
open Filter
open scoped Topology

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- All fits are real. A quantum covariance is the real part of the
Hilbert space scalar product of two spin actions. -/
def fit (z y : V) := (⟪z,y⟫_ℂ).re
def residual (z y : V) := y - (fit z y:ℂ) • z
def noise (z y : V) := ‖y‖^2 - fit z y^2

variable {z y y₀ u : V}

theorem fit_add (z y u : V) : fit z (y+u) = fit z y+fit z u := by
  rw [fit,inner_add_right,Complex.add_re]; rfl

theorem fit_sub (z y u : V) : fit z (y-u) = fit z y-fit z u := by
  rw [fit,inner_sub_right,Complex.sub_re]; rfl

theorem fit_norm (hz : ‖z‖ = 1) (y : V) : |fit z y| ≤ ‖y‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hz,one_mul]))

theorem residual_norm (hz : ‖z‖ = 1) (y : V) : ‖residual z y‖^2 = noise z y := by
  rw [residual,norm_sub_sq (𝕜:=ℂ),norm_smul,hz,Complex.norm_real,Real.norm_eq_abs,
    mul_one,sq_abs,inner_smul_right,RCLike.re_to_complex,Complex.re_ofReal_mul,
    ←inner_conj_symm y z,Complex.conj_re]
  unfold noise fit
  ring

theorem noise_nonneg (hz : ‖z‖ = 1) (y : V) : 0 ≤ noise z y := by
  rw [←residual_norm hz]
  exact sq_nonneg _

theorem residual_sub (z y u : V) :
    residual z (y-u) = residual z y - residual z u := by
  rw [residual,residual,residual,fit_sub,Complex.ofReal_sub,sub_smul]
  abel

theorem residual_contracts (hz : ‖z‖ = 1) (y : V) : ‖residual z y‖ ≤ ‖y‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),residual_norm hz,noise]
  exact sub_le_self _ (sq_nonneg _)

theorem noise_add (h : fit z u = 0) (hy : fit y₀ u = 0) :
    noise z (y₀+u) = noise z y₀ + ‖u‖^2 := by
  rw [noise,noise,fit_add,h,norm_add_sq (𝕜:=ℂ)]
  unfold fit at hy
  rw [RCLike.re_to_complex,hy]; ring

/-- Squared error is compared only after removing the best linear
predictor. Directly subtracting two large moments would lose powers of N. -/
theorem regression (hz : ‖z‖ = 1) (h : fit z u = 0) (hy : fit y₀ u = 0) (y : V) :
    |fit z y-fit z y₀| ≤ ‖y-(y₀+u)‖ ∧
    |Real.sqrt (noise z y)-Real.sqrt (noise z y₀+‖u‖^2)| ≤ ‖y-(y₀+u)‖ := by
  constructor
  · simpa only [fit_sub,fit_add,h,add_zero] using fit_norm hz (y-(y₀+u))
  rw [←noise_add h hy,←residual_norm hz,←residual_norm hz,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [←residual_sub]
  exact residual_contracts hz _

end Squeezing.PairNoise
