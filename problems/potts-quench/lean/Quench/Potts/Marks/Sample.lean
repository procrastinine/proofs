module

public import Quench.Potts.Marks.Moment
public import Quench.Potts.Marks.Translation

/-!
# Finite spatial Fejér weights in a block moment

After projecting onto a momentum difference, the spatial average
of a spin is a finite geometric sum. The identity also includes
blocks wrapping around the circumference.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Heat SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} [NeZero n]

theorem sample_norm (S : RowSpectrum C n) (f : C → ℝ) (j : ℕ) (i k : Fin n → C) :
    ‖S.entry (sample j f) i k‖^2 =
      ‖∑ a ∈ range j, S.ratio i k ^ a‖^2 / (j:ℝ)^2 * ‖S.spin f i k‖^2 := by
  rw [S.spin_average,← Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  simp only [norm_mul,norm_inv,Complex.norm_natCast,mul_pow,inv_pow,div_eq_mul_inv]
  ring

end Quench.Potts.RowSpectrum
