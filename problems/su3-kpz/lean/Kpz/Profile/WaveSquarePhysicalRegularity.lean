import Kpz.Profile.WaveSquareColumnAnnulus
import Kpz.Profile.WaveSquareColumnDerivative
import Kpz.Profile.WaveSquarePhysicalTime

/-!
# Time regularity in Hilbert–Schmidt norm

The two estimates use distinct features of the rectangle law. Moving
along a short edge controls the operator increment in time. Moving the
Fourier integral away from the unit circle controls the tail in the
column index. Together they justify differentiating the whole
Hilbert–Schmidt correction.
-/

noncomputable section

open MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Schur Square.Circle

variable (n : ℕ) [NeZero n] {K₀ : Op Space} {t : ℝ}

theorem regular_columns (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) R, ∀ j : ℤ,
      ‖Kernels.lift (regular n t) j‖ ≤ C*(0.95:ℝ)^(4*j.natAbs) := by
  obtain ⟨A,hA⟩ := kernel_window n R
  refine ⟨30*|A|,by positivity,fun t ht j => ?_⟩
  rw [regular_of_nonneg n ht.1]
  exact annular_column (analytic n ht.1) (abs_nonneg A)
    (fun p hp => (hA t ht p hp).trans (le_abs_self A)) j

variable (hk : ∀ j : ℤ, K₀ (basis j) = if 0 ≤ j then basis j else -(basis j))

include hk

theorem regular_continuous (T : ℝ) :
    ContinuousOn (fun r => Kernels.lift (regular n r)) (Icc 0 T) := by
  obtain ⟨A,ha,hA⟩ := variation_window n hk T
  obtain ⟨B,hb,hB⟩ := regular_columns n T
  apply column_continuous (add_nonneg ha hb)
  · intro s hs r hr
    exact (hA s hs r hr).1.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hr.1.le)
  intro s hs j
  exact (hB s hs j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (by positivity))

theorem regular_derivative (ht : 0 ≤ t) :
    DifferentiableWithinAt ℝ (fun r => Kernels.lift (regular n r)) (Ici t) t := by
  obtain ⟨A,ha,hA⟩ := variation_window n hk t
  obtain ⟨B,hb,hB⟩ := regular_columns n (t+1)
  apply column_derivative (D:=sumDrift n K₀ t) (add_nonneg ha hb)
  · intro r hr
    exact (hA t ⟨ht,le_rfl⟩ r hr).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (pow_nonneg hr.1.le _))
  intro r hr j
  have hu : t+r^2 ∈ Icc (0:ℝ) (t+1) :=
    ⟨add_nonneg ht (sq_nonneg _),add_le_add le_rfl (pow_le_one₀ hr.1 hr.2)⟩
  exact (hB _ hu j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (by positivity))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
