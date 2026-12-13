module

public import Squeezing.GraphEnergyGaussianSeedSignal

@[expose] public section

/-!
# The measured spin components in the same normalization as the spectrum

For the finite-time comparison use the charge divided by the square root
of volume and the y spin multiplied by the inverse shear and divided by
the same square root. The factors of four below convert spin halves to
the convention used in the spin covariance.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


def yAxis (s : Spin.System β χ m) (u : ℕ → ℝ) (n : ℕ) :=
  (s.spacing.step n:ℂ) • translate (s.f.H n) ((slope s u n:ℂ) • jy (s.f.sites n))
    (duration s u n)

theorem yAxis_eq (hu : Window s.spacing u) (n : ℕ) :
    yAxis s u n = (χ:ℂ) • observed (s.f.H n) (Spin.plane (s.f.sites n) m)
      (Real.sqrt (s.f.sites n)) (duration s u n) := by
  have he := observed_form hu n
  rw [trial,translate_sub,translate_unchanged (s.f.hermitian n) (s.axial n),scalar_sub,
    axial] at he
  exact (sub_left_inj.mp he).symm

theorem y_star (N : ℕ) : star (jy N) = jy N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric 1 0)

theorem z_star (N : ℕ) : star (jz N) = jz N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (Axial.spin_ladder N).symmetric

theorem real_cross {N : ℕ} {ρ : Op N} (h : 0 ≤ ρ) :
    MixedNoise.cross ρ = 4/(N:ℝ) * mean ρ (jz N*jy N) := by
  have he := Ward.mean_star h (jz N*jy N)
  rw [star_mul,z_star,y_star] at he
  rw [MixedNoise.cross,mean_add,he]
  ring

theorem step_sq (s : Spin.System β χ m) (n : ℕ) :
    s.spacing.step n ^ 2 = (s.f.sites n:ℝ)⁻¹ := by
  change (Real.sqrt (s.f.sites n))⁻¹^2 = _
  rw [inv_pow,Real.sq_sqrt (s.volume n).le]

theorem Twirl.cross_eq (w : Twirl s σ) (u : ℕ → ℝ) (n : ℕ) :
    slope s u n * MixedNoise.cross (Seed.measured s σ (duration s u) n) =
      4 * mean (σ n) (charge s n * yAxis s u n) := by
  rw [real_cross ((w.measured _).pos n),Seed.measured,after_mean,
    translate_mul (s.f.hermitian n),translate_unchanged (s.f.hermitian n) (s.axial n),
    yAxis,translate_smul,charge,axial,scalar_mul,mul_scalar,mul_scalar,
    mean_scale,mean_scale,mean_scale]
  rw [show ∀ a b c : ℝ, a*(a*(b*c)) = a^2*b*c by intros; ring,step_sq]
  ring

theorem Twirl.yy_eq (w : Twirl s σ) (u : ℕ → ℝ) (n : ℕ) :
    slope s u n^2 * secondY (Seed.measured s σ (duration s u) n) =
      4 * Ward.prepared (σ n) (yAxis s u n)^2 := by
  rw [secondY,yAxis,prepared_smul (w.pos n),mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    step_sq,←after_rms (s.f.hermitian n),←show Seed.measured s σ (duration s u) n =
      evolve (propagator (s.f.H n) (duration s u n)) (σ n) from rfl,
    prepared_smul ((w.measured _).pos n),mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    prepared_sq ((w.measured _).pos n),y_star,←sq]
  ring

theorem Twirl.zz_eq (w : Twirl s σ) (n : ℕ) :
    secondZ (σ n) = 4 * Ward.prepared (σ n) (charge s n)^2 := by
  rw [secondZ,charge,axial,prepared_smul (w.pos n),mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,step_sq,prepared_sq (w.pos n),z_star,←sq]
  ring


end Squeezing.Velocity.Pointer.Seed
