module

public import Quench.Three.Short.Row
public import Quench.Three.Short.Gap
public import Quench.Three.Line.RowMass

/-!
# Angular contact estimates on finite and infinite cylinders

The positive spatial difference on the square controls the same
difference projected to the vacuum. Increasing the second period
changes each projected term by a fixed multiple of the row average,
times an exponentially decreasing aspect factor.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u a C : ℝ}

open Heat RowSpectrum Period Modular

variable [NeZero n]

local notation "X" => (Fin n → Colour)
local notation "V" => (ringVacuum Colour n)

variable {S : RowSpectrum Colour n}


theorem RowModulus.vacuum (r : RowModulus f a C) (h : IsolatedVacuum S)
    (ho : S.Orthonormal) (hg : 1 ≤ growth Colour normalization n)
    (hj : 2*j ≤ n) :
    |vacuumMode S f 0 0 - vacuumMode S f 0 j| ≤
      (2*C/projectionGap) * ((j:ℝ)/n)^a * meanSpin normalization f n := by
  have hn := NeZero.pos n
  have h₀ := vacuum_anti S f 0 (Nat.zero_le j)
  have hh := h.square_difference f hj
  have hp := projectionGap_pos
  have h₁ := le_mul_of_one_le_right (mul_nonneg hp.le (sub_nonneg.mpr h₀))
    (one_le_pow₀ (n := n) hg)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hh (pow_nonneg (zero_le_one.trans hg) n))
  have he := square_row ho f hn
  rw [Nat.sub_zero] at he
  rw [mul_assoc 2,sub_mul,he,square_row ho f (by omega : j<n)] at h₂
  have h₃ := (le_abs_self _).trans (r n j (by omega)).2
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
  apply le_of_mul_le_mul_left _ hp
  exact (h₂.trans (mul_le_mul_of_nonneg_left h₃ zero_le_two)).trans_eq (by field_simp)

theorem RowModulus.base (r : RowModulus f a C) (h : IsolatedVacuum S)
    (ho : S.Orthonormal) (hf : ∑ i, f i = 0) (hg : 1 ≤ growth Colour normalization n) :
    vacuumMode S f 0 0 ≤ C * meanSpin normalization f n := by
  have hn := NeZero.pos n
  refine (vacuum_le_square h f 0 0 (n-0)).trans ?_
  exact (Period.row_bound ho hf hg 0 hn).trans (r n 0 hn).1

theorem RowModulus.finite {U : ℝ} {L : ℕ} (r : RowModulus f a C) (h : IsolatedVacuum S)
    (ho : S.Orthonormal) (hf : ∑ i, f i = 0) (hg : 1 ≤ growth Colour normalization n)
    (hu : S.squareSize ell n ≤ U) (hl : 2*n ≤ L) (hj : 2*j ≤ L) :
    |S.squareMode ell f 0 j (L-j) / S.squareSize ell L - vacuumMode S f 0 j| ≤
      ((1+U)*C) * Period.aspect n L * meanSpin normalization f n := by
  have hn := NeZero.pos n
  have h₀ := zero_le_one.trans ((S.squareSize_ge calibrated n).trans hu)
  have h₁ := (Period.row_bound ho hf hg 0 hn).trans (r n 0 hn).1
  have h₂ : Period.factor n L j ≤ Period.aspect n L := by
    rw [Period.factor,Period.aspect,exp_le_exp]
    exact sub_le_self _ (by positivity)
  have h₃ : 0 ≤ S.squareMode ell f 0 0 (n-0) :=
    (vacuumMode_nonneg _ _ _ _).trans (vacuum_le_square h f 0 0 _)
  refine (Period.inner h hu f 0 hj hl (Nat.zero_le n) (Nat.zero_le j)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₁ h₃
    (mul_nonneg (by positivity) ((Period.factor_pos _ _ _).le.trans h₂))).trans_eq (by ring)

end Quench.Potts.Three.Magnetic
end
