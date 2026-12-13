module

public import Quench.Three.Line.Exterior
public import Quench.Three.Vacuum.Envelope

/-!
# One square controls the spin weight of every angular mode
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

namespace Period

open Heat

variable [NeZero M] {S : RowSpectrum Colour M}

/-- Unnormalized angular average at fixed positive or zero separation,
extended by zero past one turn around the square. -/
def row (f : Colour → ℝ) (M : ℕ) [NeZero M] (j : ℕ) :=
  if h : j < M then intervalMean M fun p : Fin M =>
    SpinTorus.correlation normalization f (⟨j,h⟩ : Fin M) p else 0

theorem row_nonneg (hf : ∑ i, f i = 0) (j : ℕ) : 0 ≤ row f M j := by
  unfold row
  split
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
      (sum_nonneg fun p _ => correlation_nonneg calibrated hf _ p)
  exact le_rfl

theorem sum_row (f : Colour → ℝ) (M : ℕ) [NeZero M] :
    (∑ i : Fin M, row f M i.val) = M * meanSpin normalization f M := by
  rw [meanSpin_eq,susceptibility, intervalMean,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))]
  refine sum_congr rfl fun i _ => ?_
  rw [row,dite_eq_left i.isLt]
  rfl

theorem choose_row (f : Colour → ℝ) (M : ℕ) [NeZero M] :
    ∃ t < M, row f M t ≤ meanSpin normalization f M := by
  by_contra! h
  have hu := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin M))
    (fun i _ => h _ i.isLt)
  rw [sum_row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact lt_irrefl _ hu

theorem row_bound (hS : S.Orthonormal) (hf : ∑ i, f i = 0)
    (hg : 1 ≤ growth Colour normalization M) (k : ℤ) (hj : j < M) :
    S.squareMode ell f k j (M-j) ≤ row f M j := by
  let i : Fin M := ⟨j,hj⟩
  have hm := hS.mode_bound calibrated f i (harmonic_period k M)
  simp only [abs_of_nonneg (correlation_nonneg calibrated hf _ _)] at hm
  have hp : 0 ≤ S.squareMode ell f k j (M-j) := by
    rw [mode_outgoing]
    exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg ((S.line i).square_nonneg _ _) _)
      (outgoing_nonneg _ _ _ _ _)
  refine (le_mul_of_one_le_right hp (one_le_pow₀ (n := j+(M-j)) hg)).trans ?_
  rw [S.squareMode_mul calibrated,row,dite_eq_left hj,intervalMean,← div_eq_inv_mul]
  exact hm

theorem one_row (hS : S.Orthonormal) (hf : ∑ i, f i = 0)
    (hg : 1 ≤ growth Colour normalization M) (k : ℤ) (j : ℕ) :
    ∃ t < M, t ≤ j ∧
      S.squareMode ell f k t (M-t) ≤ row f M j + meanSpin normalization f M := by
  rcases lt_or_ge j M with h|h
  · exact ⟨j,h,le_rfl,(row_bound hS hf hg k h).trans
      (le_add_of_nonneg_right (meanSpin_nonneg calibrated f M))⟩
  obtain ⟨t,ht,hu⟩ := choose_row f M
  exact ⟨t,ht,ht.le.trans h,(row_bound hS hf hg k ht).trans
    (hu.trans (le_add_of_nonneg_left (row_nonneg hf _)))⟩

end Period

end Quench.Potts.Three.Magnetic
end
