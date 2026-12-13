module

public import Quench.Kubo.WaveGrid

/-!
# The exact Fourier correction for a momentum cell

The transform of a cell includes a factor sinc. Centring the cosine
inside the cell keeps this factor bounded below throughout a ring,
including at the site opposite the detector.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} {p : ℝ} {k : ℤ}

open MeasureTheory

variable {Q ε : ℝ} {F : ℤ → ℝ}

theorem cells_weighted (hQ : 0 < Q) (F : ℤ → ℝ) (n : ℕ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    (∫ κ, g κ * cells n Q F κ) =
      ∑ j : Fin n, (∫ κ in Set.Ico ((signedIndex j:ℝ)/Q) ((signedIndex j+1)/Q), g κ)
        * F (signedIndex j) := by
  let s (j : ℤ) := Set.Ico ((j:ℝ)/Q) ((j+1)/Q)
  have he (j : ℤ) (κ : ℝ) :
      g κ * (s j).indicator (fun _ : ℝ => F j) κ =
        (s j).indicator (fun x : ℝ => g x * F j) κ := by
    by_cases h : κ ∈ s j <;> simp [h]
  rw [cells_eq hQ]
  change (∫ κ, g κ * (∑ j ∈ univ.image (signedIndex (n := n)),
    (s j).indicator (fun _ : ℝ => F j)) κ) = _
  simp only [Finset.sum_apply,Finset.mul_sum,he]
  rw [integral_finsetSum,sum_image (signedIndex_injective n).injOn]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_indicator (show MeasurableSet (s (signedIndex i)) from measurableSet_Ico),
      integral_mul_const]
  intro i _
  rw [integrable_indicator_iff (show MeasurableSet (s i) from measurableSet_Ico)]
  exact (hg.mul continuous_const).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem cell_cos (hQ : 0 < Q) (r y : ℝ) :
    (∫ κ in Set.Ico (y/Q) ((y+1)/Q), cos (r*κ - r/(2*Q))) =
      Q⁻¹ * sinc (r/(2*Q)) * cos (r*(y/Q)) := by
  have h : y/Q ≤ (y+1)/Q := div_le_div_of_nonneg_right (by linarith) hQ.le
  by_cases hr : r = 0
  · simp only [hr,zero_mul,zero_div,sub_zero,cos_zero,sinc_zero,setIntegral_const,smul_eq_mul,
      volume_real_Ico,max_eq_left (by positivity : 0 ≤ Q⁻¹),mul_one,add_div,one_div,add_sub_cancel_left]
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_mul_sub cos hr,integral_cos,smul_eq_mul,
    show r*((y+1)/Q)-r/(2*Q) = r*(y/Q)+r/(2*Q) by ring,
    sin_add,sin_sub,sinc_of_ne_zero (div_ne_zero hr (by positivity))]
  field_simp
  ring

theorem cells_cos (hQ : 0 < Q) (F : ℤ → ℝ) (n : ℕ) (r : ℝ) :
    (∫ κ, cos (r*κ - r/(2*Q)) * cells n Q F κ) =
      sinc (r/(2*Q)) * ∫ κ, cells n Q (fun k => cos (r*(k/Q))*F k) κ := by
  rw [cells_weighted hQ F n (by fun_prop),cells_integral hQ]
  simp only [cell_cos hQ,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

end Quench.Potts.Kubo
end
