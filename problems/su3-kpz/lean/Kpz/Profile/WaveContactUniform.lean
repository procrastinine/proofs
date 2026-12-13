import Kpz.Profile.WaveContactWardShell

/-!
# Rectangular pair spins at consecutive widths

The estimates apply to arbitrary realizations of the rectangular
representations, including the auxiliary registers of the row model.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


open RectangleModule

variable [Nonempty ι] [NeZero d] {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {a s t : ℕ}

lemma width_lower (a s t : ℕ) :
    (s:ℝ)^2/2 ≤ 2 * (halfWidth a s ^ 2 + halfWidth a t ^ 2) := by
  unfold halfWidth
  nlinarith [sq_nonneg ((t:ℝ) + a), show 0 ≤ (s:ℝ)*a by positivity, sq_nonneg (a:ℝ)]

omit [Nonempty ι] [NeZero d] [Nonempty κ] in
lemma paired_hermitian (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha : a < d) : (diagonalAction R.centered S.centered)ᴴ = diagonalAction R.centered S.centered :=
  diagonalAction_star (twoPoint_adjoint (R.centered_quadratic ha.le))
    (twoPoint_adjoint (S.centered_quadratic ha.le))

theorem paired_count (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha : a < d) (hs : 1 ≤ s) (ht : s ≤ t) (h₁ : t ≤ s+1)
    (hv : (flatten (diagonalAction R.centered S.centered)).IsHermitian) (hj : 1 ≤ J) :
    (∑ i, if |hv.eigenvalues i|≤J then (1:ℝ) else 0) ≤
      32*d*J^2 * Fintype.card ((ι × κ) × Fin d) / (s:ℝ)^2 :=
  (rectangular_pair R S ha).count_uniform (paired_hermitian R S ha)
    (width_lower a s t) (relativeScalar_le ha ht h₁) (Nat.cast_pos.mpr hs) hj hv

theorem paired_inverse_uniform (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (ht : s ≤ t) (h₁ : t ≤ s+1) :
    IsUnit (flatten (diagonalAction R.centered S.centered)) ∧
      normalizedHS (Ring.inverse (flatten (diagonalAction R.centered S.centered)))^2 ≤
        200*d*Real.log (2*s)/(s:ℝ)^2 := by
  have hu := paired_unit R S ha₀ ha ht (z := 0) (by norm_num)
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at hu
  have hz := paired_hermitian R S ha
  have hv : (flatten (diagonalAction R.centered S.centered)).IsHermitian := by
    rw [Matrix.IsHermitian, flatten_adjoint,hz]
  exact ⟨hu,(rectangular_pair R S ha).inverse_uniform hz (width_lower a s t)
    (relativeScalar_le ha ht h₁) hs hv hu (paired_gap_eigenvalues R S ha₀ ha ht hv)⟩

end Kpz.Profile.Scatter.Ward
