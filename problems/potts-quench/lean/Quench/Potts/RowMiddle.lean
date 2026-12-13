module

public import Quench.Potts.RowEvolution

/-!
# The positive row pair on the full vertical line through the centre
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l : ℝ}
  (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C) {z : ℂ}

theorem Vacuum.entire_middle_ne (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z.re = 1/2) : Ω.line.entireValue l z ≠ 0 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty C)
  have hp (b : Bool) : 0 < ‖Pressure.cell l b z‖ := by
    obtain ⟨v,hv,he⟩ := Pressure.cell_pos hl hl' hz b
    rw [he,Complex.norm_of_nonneg hv.le]
    exact hv
  have h : 0 < ‖Ω.line.entireValue l z‖ * Ω.x (fun _ => a) := by
    rw [Pressure.constant_norm Ω hq hl hl' a hz]
    exact sum_pos (fun d _ => mul_pos (prod_pos fun _ _ => hp _) (Ω.pos d)) univ_nonempty
  exact norm_pos_iff.mp (pos_of_mul_pos_left h (Ω.pos _).le)

theorem reflect_middle (hz : z.re = 1/2) : reflect z = z := by
  apply Complex.ext <;> simp [reflect,hz]
  ring

namespace RowLine

/-- With a complex parameter on the middle line the row pair still
has a nonnegative spectrum. -/
def middleSquare (l : ℝ) (z : ℂ) :=
  ‖L.entireValue l z‖^2 / ‖Ω.line.entireValue l z‖^2

theorem middleSquare_centre (l : ℝ) : L.middleSquare Ω l (1/2) = L.square Ω l := rfl

theorem middleSquare_nonneg (l : ℝ) (z : ℂ) : 0 ≤ L.middleSquare Ω l z := by
  unfold middleSquare
  positivity

theorem entire_paired (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z.re = 1/2) :
    L.value ((shift (finRotate n)).map Complex.ofReal) * L.entireValue l z ^ 2 =
      (↑(‖L.entireValue l z‖^2:ℝ):ℂ) := by
  have he := L.entire_reflection hq hl hl' z
  rw [show 1 - star z = z from reflect_middle hz] at he
  have hu : L.value ((shift (finRotate n)).map Complex.ofReal) *
      L.value ((shift (finRotate n).symm).map Complex.ofReal) = 1 := by
    rw [L.shift_exp,L.physical_shift_exp,← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  rw [sq,← mul_assoc]
  nth_rw 1 [he]
  rw [← mul_assoc,hu,one_mul,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem pairRow_middle (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z.re = 1/2) : L.pairRow Ω l z = (L.middleSquare Ω l z : ℂ) := by
  have he := Ω.line.entire_paired hq hl hl' hz
  rw [vacuum_shift,one_mul] at he
  rw [pairRow, div_pow, ← mul_div_assoc, L.entire_paired hq hl hl' hz, he,
    middleSquare,Complex.ofReal_div]

theorem middleSquare_reduced (P : Bulk l) (z : ℂ) :
    L.middleSquare Ω l z = ‖L.reduced P z‖^2 / ‖Ω.line.reduced P z‖^2 := by
  rw [middleSquare,reduced,reduced,norm_mul,norm_mul,← div_pow,← div_pow,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]

theorem corrected_middle (P : Bulk l) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z.re = 1/2) :
    L.correctedPair P z = (↑(‖L.reduced P z‖^2:ℝ):ℂ) := by
  rw [L.corrected_reflect P hq hl hl' (Pressure.centre_band_of_re hz),reflect_middle hz,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end RowLine

end Quench.Potts
end
