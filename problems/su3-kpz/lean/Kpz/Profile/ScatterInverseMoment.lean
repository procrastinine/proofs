import Kpz.Profile.ScatterWardBound
import Kpz.Profile.ScatterWardEqual
import Kpz.Profile.ScatterWardUnequal
import Kpz.Profile.ScatterWardPair

/-!
# The inverse moment for equal and consecutive rectangular widths

The constant depends only on the defining dimension. Both matrices
may be arbitrary realizations of their respective rectangular modules.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter

open RectangleModule Ward

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ} [NeZero d]

lemma paired_unit (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha₀ : 1 ≤ a) (ha : a < d) (ht : s ≤ t) {z : ℝ} (hz : |z| < 1/2) :
    IsUnit (flatten (diagonalAction R.centered S.centered) - (z:ℂ) • 1) := by
  rcases ht.eq_or_lt with he|he
  · subst t
    exact equal_unit R S ha₀ ha (by rw [Complex.ofReal_re]; linarith)
  exact unequal_unit R S ha he hz

lemma paired_gap_eigenvalues (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha₀ : 1 ≤ a) (ha : a < d) (ht : s ≤ t)
    (hv : (flatten (diagonalAction R.centered S.centered)).IsHermitian) (i : (ι × κ) × Fin d) :
    1/2 ≤ |hv.eigenvalues i| := by
  by_contra! h
  have hu := paired_unit R S ha₀ ha ht h
  rw [IsUnit.sub_iff, ← Algebra.algebraMap_eq_smul_one, ← spectrum.notMem_iff,
    hv.spectrum_eq_image_range] at hu
  exact hu ⟨_, ⟨i,rfl⟩,rfl⟩

theorem paired_inverse_moment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
        [Fintype κ] [DecidableEq κ] [Nonempty κ] (a s t : ℕ)
        (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
        (_ha₀ : 1 ≤ a) (_ha : a < d) (_hs : 1 ≤ s) (_ht : s ≤ t) (_h₁ : t ≤ s+1),
        IsUnit (flatten (diagonalAction R.centered S.centered)) ∧
          normalizedHS (Ring.inverse (flatten (diagonalAction R.centered S.centered)))^2 ≤
            C * Real.log (2*s) / (s:ℝ)^2 := by
  refine ⟨Ward.bound d, Ward.bound_pos d, ?_⟩
  intro ι κ _ _ _ _ _ _ a s t R S ha₀ ha hs ht h₁
  have hu := paired_unit R S ha₀ ha ht (z := 0) (by norm_num)
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at hu
  have hZ := diagonalAction_star (twoPoint_adjoint (R.centered_quadratic ha.le))
    (twoPoint_adjoint (S.centered_quadratic ha.le))
  have hv : (flatten (diagonalAction R.centered S.centered)).IsHermitian := by
    rw [Matrix.IsHermitian, flatten_adjoint, hZ]
  refine ⟨hu, (rectangular_pair R S ha).inverse_bound hZ ?_ (relativeScalar_le ha ht h₁)
    hs hv hu (paired_gap_eigenvalues R S ha₀ ha ht hv)⟩
  unfold halfWidth
  nlinarith [sq_nonneg ((t:ℝ) + a), show 0 ≤ (s:ℝ)*a by positivity, sq_nonneg (a:ℝ)]

end Kpz.Profile.Scatter
