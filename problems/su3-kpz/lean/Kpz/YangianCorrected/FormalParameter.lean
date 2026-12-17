import Kpz.YangianCorrected.MixedEvaluation
import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# A formal spectral parameter

Embedding a series in the inverse parameter into a Laurent series
algebra lets us regard the first auxiliary line as a physical spin
while retaining all its coefficients.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

namespace Parameter

open HahnSeries
abbrev Laurent (A : Type*) [Ring A] := HahnSeries ℤ A

def variableU : Laurent A := single (-1) 1

def generate (M : ℕ → A) : Laurent A :=
  ofPowerSeries ℤ A (PowerSeries.mk M)

theorem centralU : Central (variableU (A:=A)) := by
  intro X
  ext k
  rw [variableU,coeff_single_mul,coeff_mul_single,one_mul,mul_one]

theorem coeff_generate (M : ℕ → A) (k : ℕ) : (generate M).coeff k = M k := by
  rw [generate,ofPowerSeries_apply_coeff,PowerSeries.coeff_mk]

theorem generate_mul (M N : ℕ → A) :
    generate (convolution M N) = generate M * generate N := by
  rw [generate,generate,generate,convolution_mk,map_mul]

theorem generate_add (M N : ℕ → A) :
    generate (fun i => M i + N i) = generate M + generate N := by
  have ha : PowerSeries.mk (fun i => M i + N i) = PowerSeries.mk M + PowerSeries.mk N := by
    ext i
    rw [map_add,PowerSeries.coeff_mk,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  rw [generate,generate,generate,ha,map_add]

theorem generate_lag (M : ℕ → A) : variableU * generate (lag M) = generate M := by
  have hm : PowerSeries.mk (lag M) = PowerSeries.X * PowerSeries.mk M := by
    ext k
    cases k with
    | zero => simp [lag]
    | succ k => rw [PowerSeries.coeff_mk,← pow_one (PowerSeries.X (R:=A)),PowerSeries.coeff_X_pow_mul,lag,PowerSeries.coeff_mk]
  rw [generate,hm,map_mul,ofPowerSeries_X,← mul_assoc,variableU,single_mul_single]
  simp [generate]

variable [Algebra ℂ A]

def const : A →ₐ[ℂ] Laurent A := { HahnSeries.C with commutes' := fun _ => rfl }

theorem const_def (x : A) : const x = single 0 x := rfl

theorem generate_left (x : A) (M : ℕ → A) :
    generate (fun k => x*M k) = const x * generate M := by
  have hm : PowerSeries.mk (fun k => x*M k) = PowerSeries.C x * PowerSeries.mk M := by
    ext i
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  rw [generate,hm,map_mul,ofPowerSeries_C]
  rfl

theorem generate_right (x : A) (M : ℕ → A) :
    generate (fun k => M k*x) = generate M * const x := by
  have hm : PowerSeries.mk (fun k => M k*x) = PowerSeries.mk M * PowerSeries.C x := by
    ext i
    rw [PowerSeries.coeff_mul_C,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  rw [generate,hm,map_mul,ofPowerSeries_C]
  rfl

variable {q j : Triple A} {M : ℕ → Block A}

theorem generator_spin (hm : Intertwiner q j M) (i : Axis) :
    generate M * const (total q i) = const (total q i) * generate M := by
  rw [← generate_left,← generate_right]
  exact congrArg generate (funext fun k => (sub_eq_zero.mp (hm.invariant k i)).symm)

theorem generator_level (hm : Intertwiner q j M) (i : Axis) :
    generate M * (variableU * const (T i) + const (minus q j i)) =
      (variableU * const (T i) + const (plus q j i)) * generate M := by
  have ht : (fun k => M k * T i + lag M k * minus q j i) =
      (fun k => T i * M k + plus q j i * lag M k) := by
    funext k
    have hh := congrFun (hm.intertwines k) i
    simp only [error,solved,applyPair,Pi.add_apply,Pi.zero_apply] at hh
    linear_combination (norm := abel) -hh
  have hh := congrArg generate ht
  rw [generate_add,generate_add,generate_left,generate_left,generate_right,generate_right] at hh
  have hl : Central (variableU (A:=Block A)) := centralU
  replace hh := congrArg (fun x : Laurent (Block A) => variableU * x) hh
  change variableU * _ = variableU * _ at hh
  rw [mul_add,mul_add,← mul_assoc,hl (generate M),mul_assoc,← mul_assoc _ (generate (lag M)),
    generate_lag,← mul_assoc,← mul_assoc _ (const (plus q j i)),hl (const (plus q j i)),
    mul_assoc (const (plus q j i)),generate_lag,mul_assoc (generate M) variableU,← mul_assoc variableU (const (T i)),← mul_add,← add_mul] at hh
  exact hh

end Parameter
end Fundamental
end Kpz.Yangian.Corrected

