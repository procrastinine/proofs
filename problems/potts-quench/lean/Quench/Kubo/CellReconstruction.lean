module

public import Quench.Kubo.CellFourier

/-!
# Exact recovery at every lattice displacement from a step function of momentum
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

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {f : C → ℝ}
  {β N δ B : ℝ}

def siteCoord (N : ℝ) {n : ℕ} (d : Fin n) : ℝ := (signedIndex d:ℝ) / (N/(2*π))

variable [NeZero n]

theorem siteCoord_bound (hN : 0 < N) (d : Fin n) :
    |siteCoord N d / (2*(n/N))| ≤ π/2 := by
  have hn := NeZero.pos n
  rw [show siteCoord N d / (2*(n/N)) = waveNumber n (signedIndex d)/2 by
    unfold siteCoord waveNumber
    field_simp,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (waveNumber_bound (signedIndex_included d)) (by norm_num)

theorem siteCoord_cos (hN : 0 < N) (d j : Fin n) :
    cos (siteCoord N d * (signedIndex j/(n/N))) =
      cos (waveNumber n (signedIndex j)*d.val) := by
  have hn := NeZero.pos n
  rw [waveNumber_cos]
  by_cases h : 2*d.val < n
  · have he : (signedIndex d:ℝ) = d.val := by rw [signedIndex,ite_eq_left h,Int.cast_natCast]
    rw [siteCoord,he,show d.val/(N/(2*π))*(signedIndex j/(n/N)) =
      waveNumber n (signedIndex j)*d.val by rw [waveNumber];field_simp,waveNumber_cos]
  have he : (signedIndex d:ℝ) = d.val-(n:ℝ) := by
    rw [signedIndex,ite_eq_right h,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [siteCoord,he,show (d.val-(n:ℝ))/(N/(2*π))*(signedIndex j/(n/N)) =
    waveNumber n (signedIndex j)*d.val - signedIndex j*(2*π) by
      rw [waveNumber];field_simp,cos_sub_int_mul_two_pi,waveNumber_cos]

theorem site_slice (hN : 0 < N) (β t A : ℝ) (f : C → ℝ) (d : Fin n) :
    (∫ κ, cos (siteCoord N d*κ - siteCoord N d/(2*(n/N))) * slice β t 0 f n (n/N) A κ) =
      sinc (siteCoord N d/(2*(n/N))) * (2*π*(N/(2*π) *
        deriv (localized β (β*t/(2*π)) f f n d.val) 0 / A)) := by
  have hn := NeZero.pos n
  rw [slice,cells_cos (by positivity),cells_integral (by positivity)]
  simp only [weightedMode,zero_mul,cos_zero,one_mul,siteCoord_cos hN]
  simp only [← mul_div_assoc (cos _) (mode _ _ _ _ _) A,← sum_div,mode_inverse]
  field_simp

end Quench.Potts.Kubo
end
