module

public import Quench.Potts.Marks.HarmonicVacuum

/-!
# Removing the vacuum scalar from the projected square trace

After the discrete angular sum, only one momentum difference
contributes. Dividing the marked and unmarked sums by the same power
of the vacuum eigenvalue gives nonnegative entries bounded by the
squared spin matrix elements.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {M L : ℕ} {l : ℝ} {P : Bulk l} (D : Calibrated C P) (S : RowSpectrum C M)

include D

theorem base_growth (i : Fin M → C) :
    S.base P i = (S.line i).square (ringVacuum C M) l * growth C P M := by
  rw [growth,vacuum_bare _ P D.ang D.acute,RowLine.square_bare _ _ P D.ang D.acute]
  rfl

theorem squareSize_mul (L : ℕ) :
    S.squareSize l L * growth C P M ^ L = unmarked C (scale P) (bond l) M L := by
  rw [trace_bulk D,S.expansion D _ (by norm_num),squareSize,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_pow,← S.base_growth D,base,pow_mul]

theorem squareSize_ge (L : ℕ) : 1 ≤ S.squareSize l L := by
  apply le_of_mul_le_mul_right _ (pow_pos (growth_pos D M) L)
  rw [one_mul,S.squareSize_mul D]
  exact unmarked_lower D M L

variable [NeZero M]

theorem squareMode_mul (f : C → ℝ) (k : ℤ) (j u : ℕ) :
    S.squareMode l f k j u * growth C P M ^ (j+u) =
      S.mode P f j u (harmonic k (1/(M:ℝ))) := by
  simp only [squareMode,mode,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  unfold squareEntry strength
  split
  · rw [S.base_growth D,S.base_growth D,mul_pow,mul_pow,pow_add]
    ring
  exact zero_mul _

variable {S} [NeZero L] (h : S.Orthonormal)
include h in
theorem Orthonormal.timeMode_expansion (f : C → ℝ) (k : ℤ) (j : Fin L) :
    SpinTorus.timeMode P f k M j =
      (↑(S.squareMode l f k j.val (L-j.val) / S.squareSize l L):ℂ) := by
  have he := h.project D f j (harmonic_period k M)
  simp only [harmonic_power,mul_one_div] at he
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [timeMode,he,inv_mul_cancel_left₀ hm,← Complex.ofReal_div,
    ← S.squareMode_mul D,Nat.add_sub_of_le j.isLt.le,← S.squareSize_mul D,
    mul_div_mul_right _ _ (pow_pos (growth_pos D M) L).ne']

end Quench.Potts.RowSpectrum
