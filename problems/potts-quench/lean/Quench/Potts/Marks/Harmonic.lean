module

public import Quench.Potts.Marks.Projection
public import Quench.Potts.Columns.Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two definitions of a thermal harmonic

The heat pair is integrated over the fraction of inverse temperature
between the marks. After rotating an isotropic square lattice this
angle becomes a discrete position around the new circumference.
Both coefficients use the negative Fourier sign.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Real

def harmonic (k : ℤ) (τ : ℝ) : ℂ :=
  Complex.exp (-(2*π:ℂ) * Complex.I * k * τ)

theorem harmonic_norm (k : ℤ) (τ : ℝ) : ‖harmonic k τ‖ = 1 := by
  simp [harmonic,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem harmonic_zero (τ : ℝ) : harmonic 0 τ = 1 := by simp [harmonic]

theorem harmonic_continuous (k : ℤ) : Continuous (harmonic k) := by
  unfold harmonic
  fun_prop

variable {C : Type*} [Fintype C] [DecidableEq C] {l : ℝ}

def Spatial.timeMode (e β : ℝ) (f : C → ℝ) (k : ℤ) (j L : ℕ) :=
  ∫ τ in (0:ℝ)..1, harmonic k τ * Spatial.read e (β*τ) (β*(1-τ)) f f j L

namespace SpinTorus

def timeMode (P : Bulk l) (f : C → ℝ) (k : ℤ) (M : ℕ) [NeZero M]
    {L : ℕ} [NeZero L] (j : Fin L) :=
  ((M:ℂ)⁻¹ * ∑ r : Fin M, harmonic k ((r.val:ℝ)/M) * correlation P f j r) /
    ↑(unmarked C (scale P) (bond l) M L)

end SpinTorus

end Quench.Potts
