module

public import Quench.Potts.LogPhase

/-!
# Two diagonal lattice steps, relative to the vacuum row
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine

open Real Set

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l : ℝ}
  (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C) (P : Bulk l)

/-- The row pair after removal of its shift and vacuum factors. -/
def pairRow (l : ℝ) (z : ℂ) :=
  L.value ((shift (finRotate n)).map Complex.ofReal) *
    (L.entireValue l z / Ω.line.entireValue l z)^2

/-- Its value at the isotropic point. -/
def square (l : ℝ) :=
  ‖L.entireValue l (1/2)‖^2 / ‖Ω.line.entireValue l (1/2)‖^2

/-- The excitation energy in lattice velocity units. -/
def gap (l : ℝ) := (L.energy - Ω.energy) / velocity l

theorem vacuum_momentum : Ω.line.momentum = 0 := by
  rw [momentum,Ω.line_shift,Complex.arg_one]

theorem vacuum_shift : Ω.line.value ((shift (finRotate n)).map Complex.ofReal) = 1 := by
  rw [Ω.line.shift_exp,vacuum_momentum]
  simp

theorem pairRow_twice (z : ℂ) :
    L.pairRow Ω l z = L.twice P z / Ω.line.twice P z := by
  rw [pairRow,twice,twice,vacuum_shift,one_mul,bare,bare,mul_div_assoc,← div_pow,
    mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

theorem pairRow_corrected (z : ℂ) :
    L.pairRow Ω l z = L.correctedPair P z / Ω.line.correctedPair P z := by
  rw [L.pairRow_twice Ω P,L.twice_pair P,Ω.line.twice_pair P,
    mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

theorem square_reduced :
    L.square Ω l = ‖L.reduced P (1/2)‖^2 / ‖Ω.line.reduced P (1/2)‖^2 := by
  rw [square,reduced,reduced,norm_mul,norm_mul,← div_pow,← div_pow,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))]

theorem square_mul (hl : 0 ≤ l) (hl' : l < π/2) :
    L.square Ω l * ‖Ω.line.reduced P (1/2)‖^2 = ‖L.reduced P (1/2)‖^2 := by
  rw [L.square_reduced Ω P,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr
    (Ω.reduced_centre P hl hl')))]

theorem pairRow_centre_aux (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (P : Bulk l) : L.pairRow Ω l (1/2) = (L.square Ω l : ℂ) := by
  rw [L.pairRow_corrected Ω P,L.corrected_centre P hq hl hl',Ω.line.corrected_centre P hq hl hl',
    L.square_reduced Ω P,Complex.ofReal_div]

theorem pairRow_centre (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2) :
    L.pairRow Ω l (1/2) = (L.square Ω l : ℂ) :=
  L.pairRow_centre_aux Ω hq hl hl' (Factor.normalization hl hl')

theorem square_nonneg (l : ℝ) : 0 ≤ L.square Ω l := by unfold square;positivity

theorem square_le_one (hl : 0 ≤ l) (hl' : l < π/2) : L.square Ω l ≤ 1 := by
  have P := Factor.normalization hl hl'
  rw [L.square_reduced Ω P,div_le_one (pow_pos (norm_pos_iff.mpr
    (Ω.reduced_centre P hl hl')) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.reduced_dominated Ω P hl hl') _

theorem gap_nonneg (hl : 0 ≤ l) (hl' : l < π/2) : 0 ≤ L.gap Ω l :=
  div_nonneg (sub_nonneg.mpr (L.above_ground Ω)) (velocity_pos hl hl').le

theorem gap_eq :
    L.gap Ω l = L.rate P - Ω.line.rate P := by
  simp only [gap,velocity,rate,initial,Ω.line_energy,div_div_eq_mul_div]
  ring

theorem gap_self (l : ℝ) : Ω.line.gap Ω l = 0 := by simp [gap,Ω.line_energy]

theorem square_self (hl : 0 ≤ l) (hl' : l < π/2) : Ω.line.square Ω l = 1 :=
  div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (Ω.entire_centre hl hl')))

end Quench.Potts.RowLine
end
