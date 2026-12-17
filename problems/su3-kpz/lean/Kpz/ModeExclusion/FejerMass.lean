import Kpz.ModeExclusion.FejerEnergy

/-!
# Unit mass before any limit in the number of cells
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}

lemma cell_orthogonal (L : ℝ) (hL : 0 ≤ L) (i l : Fin j) :
    cosineIncrement (fun p => cos ((((l:ℝ)-i)*L+0)*p)*1) L =
      if i=l then L else 0 := by
  simp only [add_zero,mul_one,mul_comm (((l:ℝ)-i)*L),cosine_tent,tent,
    abs_mul,abs_of_nonneg hL]
  split_ifs with h
  · simp [h,hL]
  · have he : 1 ≤ |(l:ℝ)-i| := by
      rcases lt_or_gt_of_ne h with hi|hi
      · refine le_trans ?_ (le_abs_self _)
        rw [le_sub_iff_add_le,add_comm]
        exact_mod_cast (show i.val+1 ≤ l.val from hi)
      · refine le_trans ?_ (neg_le_abs _)
        rw [neg_sub,le_sub_iff_add_le,add_comm]
        exact_mod_cast (show l.val+1 ≤ i.val from hi)
    exact max_eq_right (sub_nonpos.mpr (le_mul_of_one_le_left hL he))

lemma spectrum_mass (P : ℝ) (hR : 0 < R) (hj : 0 < j) :
    Integrable (spectrum j P R) momentumMeasure ∧
      (∫ p, spectrum j P R p ∂momentumMeasure) = 1 := by
  have hs := spectrum_integral (F:=fun _ => 1) measurable_const (fun _ => le_of_eq abs_one) j P R 0
  simp only [mul_zero,zero_mul,cos_zero,mul_one] at hs
  refine ⟨hs.1,hs.2.trans ?_⟩
  have hm : 0 ≤ R^2/(j:ℝ) := by positivity
  simp only [test,cell_orthogonal _ hm,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,
    ← sum_add_distrib,trig]
  have hj' : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  trans ∑ _ : Fin j, (j:ℝ)⁻¹
  · refine sum_congr rfl fun i _ => ?_
    field_simp
    exact cos_sq_add_sin_sq _
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hj']

end Kpz.Profile.Gauge.Rectangular
