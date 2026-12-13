import Kpz.Profile.ScatterAdjacentAlgebra
import Kpz.Profile.ScatterInverseRTT
import Kpz.Profile.ScatterFusionRTT

/-!
# Commuting evaluation factors at fusion

Every equal rectangular pair yields, at the endpoint, two commuting
Hermitian matrices of Lie generators. Their radii increase and
decrease respectively by one half. The ordered product is the exact
quadratic numerator of the paired gate.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

def oddEdge := fusionEdge R.totalSpin R.relativeSpin 1

def plusSpin := flatten.symm (largerSpin R.totalSpin R.oddEdge (halfWidth a s))
def minusSpin := flatten.symm (smallerSpin R.totalSpin R.oddEdge (halfWidth a s))

lemma plus_minus_sum : R.plusSpin + R.minusSpin = R.pairZ := by
  rw [plusSpin, minusSpin, ← map_add, adjacent_sum, totalSpin, AlgEquiv.symm_apply_apply]

include ha₀ ha in
lemma pairZ_unit : IsUnit R.pairZ := by
  simpa using R.pairZ_shift_unit ha₀ ha (z := 0) (by simp)

include ha₀ ha in
lemma totalSpin_unit : IsUnit R.totalSpin := (R.pairZ_unit ha₀ ha).map flatten

include ha in
lemma oddEdge_anti : R.totalSpin * R.oddEdge = -(R.oddEdge * R.totalSpin) :=
  fusionEdge_anti (R.anticommutation ha.le) _

include ha₀ ha in
lemma oddEdge_square :
    R.oddEdge * R.oddEdge = -((R.totalSpin * R.totalSpin - 1) *
      (((2 * (halfWidth a s : ℂ))^2) • 1 - R.totalSpin * R.totalSpin)) := by
  simpa only [oddEdge, Complex.ofReal_one, one_pow, one_smul] using
    fusionEdge_square (R.anticommutation ha.le) (R.total_hermitian ha.le)
      (R.total_gap ha₀ ha) (R.rectangular_square ha.le) (t := 1) (by simp)

include ha₀ ha in
lemma plus_minus_product : R.plusSpin * R.minusSpin = R.fusionConstant 1 := by
  rw [plusSpin, minusSpin, ← map_mul, adjacent_product (R.totalSpin_unit ha₀ ha)
    (R.oddEdge_anti ha) (R.oddEdge_square ha₀ ha)]
  rfl

include ha₀ ha in
lemma plus_minus_adjoint : R.plusSpinᴴ = R.plusSpin ∧ R.minusSpinᴴ = R.minusSpin := by
  have hs : R.oddEdgeᴴ = -R.oddEdge := fusionEdge_skew (R.anticommutation ha.le)
    (R.total_hermitian ha.le) (R.relative_hermitian ha.le) 1
  have h := adjacent_hermitian (R.totalSpin_unit ha₀ ha) (R.oddEdge_anti ha)
    (R.total_hermitian ha.le).eq hs (halfWidth a s)
  constructor
  · apply flatten.injective
    rw [← flatten_adjoint, plusSpin, AlgEquiv.apply_symm_apply, h.1]
  apply flatten.injective
  rw [← flatten_adjoint, minusSpin, AlgEquiv.apply_symm_apply, h.2]

include ha₀ ha in
lemma plus_minus_square :
    R.plusSpin * R.plusSpin = ((((halfWidth a s - 1/2 : ℝ):ℂ) + 1)^2) • 1 ∧
    R.minusSpin * R.minusSpin = (((halfWidth a s - 1/2 : ℝ):ℂ)^2) • 1 := by
  have h := adjacent_squares (R.totalSpin_unit ha₀ ha) (R.oddEdge_anti ha)
    (R.oddEdge_square ha₀ ha)
  rw [plusSpin, minusSpin, ← map_mul, ← map_mul, h.1, h.2, map_smul, map_smul, map_one]
  push_cast
  exact ⟨rfl, rfl⟩

include ha₀ ha in
theorem adjacent_actions : Brackets R.plusSpin R.plusSpin ∧ Brackets R.minusSpin R.minusSpin ∧
    Independent R.plusSpin R.minusSpin := by
  have h : RTT (R.plusSpin + R.minusSpin) (R.plusSpin * R.minusSpin) := by
    rw [R.plus_minus_sum, R.plus_minus_product ha₀ ha]
    exact R.endpoint_RTT ha₀ ha
  have hu : IsUnit (R.plusSpin + R.minusSpin) := by rw [R.plus_minus_sum]; exact R.pairZ_unit ha₀ ha
  have h₁ := R.plus_minus_square ha₀ ha
  have h₂ := R.plus_minus_adjoint ha₀ ha
  exact h.adjacent_brackets hu h₁.1 h₁.2 h₂.1 h₂.2

include ha₀ ha in
theorem adjacent_numerator (u : ℝ) :
    fusionNumerator R.totalSpin R.relativeSpin (halfWidth a s) u 1 =
      flatten (spectralFactor R.plusSpin u 0 * spectralFactor R.minusSpin u 0) := by
  rw [spectral_product, R.plus_minus_sum, R.plus_minus_product ha₀ ha, fusionConstant,
    map_sub, map_add, map_smul, map_smul, map_one, AlgEquiv.apply_symm_apply]
  simp only [fusionNumerator, fusionEven, fusionOdd, totalSpin]
  push_cast
  module

end Kpz.Profile.Scatter.RectangleModule
