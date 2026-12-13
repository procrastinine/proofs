module

public import Quench.Potts.RowPair

/-!
# Comparing the two notions of a small level
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Set

/-- The angle fixes the number of colours. The analytic extension lets us
compare two neighbouring strips in the inversion relation. -/
structure Calibrated (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    {l : ℝ} (P : Bulk l) : Prop where
  count : q C = (2*cos l)^2
  ang : 0 ≤ l
  acute : l < π/2
  extend : P.Wide

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l m Y : ℝ}
  {P : Bulk l} (D : Calibrated C P)
  (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)

theorem calibration (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    Calibrated C (Factor.normalization hl hl') :=
  ⟨hq,hl,hl',Factor.normalization_wide hl hl'⟩

namespace Calibrated

include D

theorem vacuum_deficit (hn : 0 < n) :
    2 * Ω.line.deficit P / π ≤ 3/2 * (1/(n:ℝ)) := by
  have hu := Ω.deficit_le P hn D.count D.ang D.acute
  rw [div_le_iff₀ pi_pos]
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith [Inversion.q_le D.count]

theorem deficit (hn : 0 < n) :
    2 * L.deficit P / π ≤ L.gap Ω l + 3/2 * (1/(n:ℝ)) := by
  have hu := D.vacuum_deficit Ω hn
  rw [L.deficit_eq P Ω, L.gap_eq Ω P]
  simp only [RowLine.rate,RowLine.initial,Ω.line_energy,div_eq_mul_inv] at hu ⊢
  linarith

theorem vacuum_loss (hn : 0 < n) :
    Ω.line.centreLoss P ≤ 6 * (1/(n:ℝ)) := by
  have hh := Ω.line.corrected_endpoint P hn D.count D.ang D.acute Pick.centre_mem
  rw [Ω.line.corrected_centre P D.count D.ang D.acute,
    show (1/2:ℂ).im = 0 by norm_num,show (1/2:ℂ).re = 1/2 by norm_num,
    abs_zero,mul_zero,exp_zero,mul_one,show π*(1/2) = π/2 by ring,sin_pi_div_two,div_one] at hh
  have he := (Complex.re_le_norm _).trans hh
  rw [Complex.sub_re,Complex.one_re,Complex.ofReal_re] at he
  unfold RowLine.centreLoss
  linarith [D.vacuum_deficit Ω hn]

theorem loss (hn : 0 < n) : L.centreLoss P ≤ 1-L.square Ω l + 6 * (1/(n:ℝ)) := by
  have he := mul_le_of_le_one_left (Ω.line.centreLoss_nonneg P hn D.count D.ang D.acute)
    (L.square_le_one Ω D.ang D.acute)
  have hu := D.vacuum_loss Ω hn
  unfold RowLine.centreLoss at he hu ⊢
  rw [← L.square_mul Ω P D.ang D.acute]
  linarith

theorem low_level (hn : 0 < n) (hm : 1/(n:ℝ) ≤ m)
    (he : L.gap Ω l ≤ m ∨ 1-L.square Ω l ≤ m) : L.small P ≤ 8*m := by
  unfold RowLine.small
  rcases he with he|he
  · linarith [min_le_left (2 * L.deficit P / π) (L.centreLoss P),D.deficit L Ω hn,
      show 0 ≤ 1/(n:ℝ) by positivity]
  · linarith [min_le_right (2 * L.deficit P / π) (L.centreLoss P),D.loss L Ω hn]

theorem window (hn : 0 < n) (hm : 1/(n:ℝ) ≤ m)
    (he : L.gap Ω l ≤ m ∨ 1-L.square Ω l ≤ m) (hy : 0 < Y)
    (hr : 8*m * exp (π*Y) ≤ 1/64) : L.Window P Y :=
  ⟨hn,D.count,D.ang,D.acute,D.extend,hy,
    (mul_le_mul_of_nonneg_right (D.low_level L Ω hn hm he) (exp_pos _).le).trans hr⟩

end Calibrated

end Quench.Potts
end
