module

public import Quench.Massive.Harmonic
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier expansion and coefficient extraction along a real period
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Real
namespace Quench.Bethe.Massive

variable {n j : ℕ} {r a b : ℝ} {z c : ℂ}

def mean (f : ℂ → ℂ) := ∫ x : ℝ in 0..1, f x

def coeff (f : ℂ → ℂ) (k : ℤ) := ∫ x : ℝ in 0..1, harmonic (-k) x * f x

@[simp] theorem coeff_zero (f : ℂ → ℂ) : coeff f 0 = mean f := by simp [coeff,mean]

variable {f : ℂ → ℂ} {h : ℤ → ℂ}

private theorem real_period (hp : Function.Periodic f 1) :
    Function.Periodic (fun x : ℝ => f x) 1 := by
  intro x
  push_cast
  exact hp _

private theorem to_circle (hp : Function.Periodic f 1) :
    fourierCoeff (T := 1) (real_period hp).lift = coeff f := by
  funext k
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,coeff]
  simp only [zero_add,div_one,one_smul,Function.Periodic.lift_coe,smul_eq_mul,
    fourier_coe_apply,Complex.ofReal_one,harmonic]

theorem real_expansion (hp : Function.Periodic f 1)
    (hc : Continuous (fun x : ℝ => f x)) (hs : Summable (coeff f)) (x : ℝ) :
    HasSum (fun m => coeff f m * harmonic m x) (f x) := by
  let g : C(AddCircle (1:ℝ),ℂ) :=
    ⟨(real_period hp).lift,(QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hc⟩
  have he : fourierCoeff g = coeff f := to_circle hp
  have ht := has_pointwise_sum_fourier_series_of_summable (f := g) (he.symm ▸ hs) x
  have hg : g x = f x := (real_period hp).lift_coe x
  rw [hg] at ht
  simpa only [he,smul_eq_mul,fourier_coe_apply,Complex.ofReal_one,div_one,harmonic] using ht

theorem coeff_unique (hp : Function.Periodic f 1)
    (hs : ∀ x : ℝ, HasSum (fun k => h k * harmonic k x) (f x)) :
    coeff f = h := by
  rw [← to_circle hp]
  apply fourierCoeff_eq_of_hasSum
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    simpa only [smul_eq_mul,fourier_coe_apply,Function.Periodic.lift_coe,
      Complex.ofReal_one,div_one,harmonic,mul_comm] using hs x

end Quench.Bethe.Massive
end
