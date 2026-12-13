module

public import Squeezing.SharpPressureReadout

@[expose] public section

/-!
# The measured quadratic form in the actual density

The reference coordinate is centered at z times the measured mean.
Expanding the same product in the actual state leaves the multiplier
2z−z² on the classical energy.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed MixedNoise SpinTraces OAT ThermalQuench Exchange
open GibbsSymmetry Velocity.Pointer
open Finset hiding diag
open scoped InnerProductSpace

variable {N : ℕ} {σ : Op N} {A : Fin N → Single}
  {c : OrthonormalBasis (Config N) ℂ (Space N)}

def axes (A : Fin N → Single) (T : Mat N) :=
  ∑ i, ∑ j, (T i j:ℂ) • (site (A i) i * site (A j) j)

def fluctuation (σ : Op N) (A : Fin N → Single) (z : ℝ) (i : Fin N) :=
  site (A i) i - ((z*measured σ A i/2:ℝ):ℂ) • (1:Op N)

def observable (σ : Op N) (A : Fin N → Single) (z : ℝ) (T : Mat N) :=
  ∑ i, ∑ j, (T i j:ℂ) • (fluctuation σ A z i * fluctuation σ A z j)

theorem fluctuation_level (σ : Op N) (z : ℝ)
    (he : ∀ b i, localOp (A i) i (c b) = (sgn (b i):ℂ) • c b)
    (b : Config N) (i : Fin N) :
    fluctuation σ A z i (c b) = (value (centered σ A z) b i:ℂ) • c b := by
  rw [fluctuation,site,sub_apply,smul_apply,smul_apply,he,one_apply_eq_self,
    smul_smul,←sub_smul,value,centered]
  push_cast
  congr 1
  ring

theorem observable_level (σ : Op N) (z : ℝ) (T : Mat N)
    (he : ∀ b i, localOp (A i) i (c b) = (sgn (b i):ℂ) • c b) (b : Config N) :
    observable σ A z T (c b) = (quad T (value (centered σ A z) b):ℂ) • c b := by
  simp only [observable,sum_apply,smul_apply,mul_apply_eq_comp,fluctuation_level σ z he,
    map_smul,smul_smul,quad,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (value _ _ j:ℂ)]

theorem site_mean (σ : Op N) (A : Fin N → Single) (i : Fin N) :
    mean σ (site (A i) i) = measured σ A i / 2 := by
  rw [site,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,mean_scale,measured,mag]
  ring

theorem pair_mean (d : Density σ) (A : Fin N → Single) (z : ℝ) (i j : Fin N) :
    mean σ (fluctuation σ A z i * fluctuation σ A z j) =
      mean σ (site (A i) i * site (A j) j) -
      (2*z-z^2)/4 * (measured σ A i*measured σ A j) := by
  rw [fluctuation,fluctuation,sub_mul,mul_sub,mul_sub,mul_scalar,mul_one,scalar_mul,one_mul,
    scalar_mul,one_mul,mean_sub,mean_sub,mean_sub,mean_scale,mean_scale,mean_scale,
    mean_scale,mean_one d.trace,site_mean σ A,site_mean σ A]
  ring

theorem observable_mean (d : Density σ) (A : Fin N → Single) (z : ℝ) (T : Mat N) :
    mean σ (observable σ A z T) =
      mean σ (axes A T) - (2*z-z^2)/4 * quad T (measured σ A) := by
  simp only [observable,axes,mean_sum,mean_scale,pair_mean d,quad,Finset.mul_sum,
    mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem measured_mean (d : Density σ) (z : ℝ) (T : Mat N)
    (he : ∀ b i, localOp (A i) i (c b) = (sgn (b i):ℂ) • c b) :
    ∑ b, expval σ (c b) * quad T (value (centered σ A z) b) =
      mean σ (axes A T) - (2*z-z^2)/4 * quad T (measured σ A) := by
  rw [←observable_mean d, Density.mean_eigen c (observable_level σ z T he)]

end Squeezing.SharpPressure
