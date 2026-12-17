import Kpz.ThermalPressure.BandWeight
import Kpz.Profile.WaveDensity

/-!
# The tracial reference for the space and time coefficients
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


lemma signedGreen (j : Fin 2) (i : RowIndex d) (u : ℝ) :
    signedWeight greenFamily j.val i u = (green d (height i.1) j (width i) u : ℂ) := by
  have H : (fun t : ℝ => greenFamily i t) =
      (fun t : ℝ => ((2*π*green d (height i.1) 0 (width i) t : ℝ):ℂ)) :=
    funext (fundamental_real i.1 i.2)
  have hn : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0)
  fin_cases j
  · change signedWeight greenFamily 0 i u = (green d (height i.1) 0 (width i) u:ℂ)
    simp only [signedWeight, species, iteratedDeriv_zero, pow_zero]
    rw [congrFun H u,Complex.ofReal_mul (2*π:ℝ), ←mul_assoc, div_mul_cancel₀ _ hn,one_mul]
  · change signedWeight greenFamily 1 i u = (green d (height i.1) 1 (width i) u:ℂ)
    have hh := (green_regular d i u).differentiableAt.hasDerivAt.comp_ofReal
    rw [H] at hh
    have he := hh.unique (((green_derivative (d:=d) (height_pos i.1) (width_pos i) u).const_mul
      (2*π)).ofReal_comp)
    simp only [signedWeight, species, iteratedDeriv_one, pow_one, he, Complex.ofReal_mul
      (2*π:ℝ),Complex.ofReal_neg,←mul_assoc,div_mul_cancel₀ _ hn,neg_one_mul,neg_neg]

lemma signedWidthGreen (j : Fin 2) (i : RowIndex d) (u : ℝ) :
    (1-priorWeight i u)*signedWeight greenFamily j.val i u =
      (widthGreen d (height i.1) j (width i) u : ℂ) := by
  rw [signedGreen,widthGreen_eq (height_lt i.1).le (width_pos i), Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one]
  rfl

/-- The tracial multiple in the thermal estimate is exactly the signed density
used in the tracial Poisson approximation, with the same cutoff. -/
lemma tracial_band (j : Fin 2) (C : Cutoff) {M : ℝ} (hM : 2 ≤ M) (i : RowIndex d) (u : ℝ) :
    bandWeight priorWeight greenFamily j.val C M i u = (Cut.density C j M (i,u) : ℂ) := by
  rw [bandWeight_apply,signedWidthGreen,signedWidthGreen,Cut.density,widthWeight]
  rcases i with ⟨a,n|n⟩
  · have hM' : 0 < M := by linarith
    simp [width,C.scale_left hM' (show (0:ℝ) ≤ M by linarith),
      C.scale_left hM' (show (1:ℝ) ≤ M by linarith),
      C.scale_left hM' (show (1+1:ℝ) ≤ M by linarith)]
  · simp only [width,height,Nat.add_sub_cancel,Nat.cast_succ,add_sub_cancel_right,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]

theorem WeightLaw.band_reference {P F : Family d} {j : Fin 2} {J : ℂ}
    (h : WeightLaw P F j.val J) (C : Cutoff) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, 2 ≤ M → ∀ i (u : ℝ),
      ‖bandWeight P F j.val C M i u‖ ≤ D / (M+|u|)^(4+j.val) ∧
      M * ‖bandWeight P F j.val C M i u - J * Cut.density C j M (i,u)‖ ≤
        D / (M+|u|)^(4+j.val) := by
  obtain ⟨D,hD,he⟩ := h.band C
  refine ⟨D,hD,fun M hM i u => ?_⟩
  rw [←tracial_band j C hM i u]
  exact he M hM i u

end Kpz.ThermalPressure
