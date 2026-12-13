import Kpz.Profile.ScatterPairStrip
import Kpz.Profile.ScatterPositiveTransport
import Kpz.Profile.ScatterSites

/-!
# The positive metric for two equal rectangles

The highest vector has exchange eigenvalue one. All entries of both
auxiliary actions preserve the positive spectral subspace, so joint
cyclicity makes it the whole space. This proves positive definiteness
throughout the open strip without a decomposition into diagrams.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped ComplexOrder

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s)

def totalSpin := flatten R.pairZ
def relativeSpin := flatten R.pairY

lemma total_hermitian (ha : a ≤ d) : R.totalSpin.IsHermitian := by
  rw [Matrix.IsHermitian, totalSpin, flatten_adjoint, pairZ, conjTranspose_add,
    twoPoint_adjoint (R.pairA_quadratic ha), twoPoint_adjoint (R.pairB_quadratic ha)]

lemma relative_hermitian (ha : a ≤ d) : R.relativeSpin.IsHermitian := by
  rw [Matrix.IsHermitian, relativeSpin, flatten_adjoint, pairY, conjTranspose_sub,
    twoPoint_adjoint (R.pairA_quadratic ha), twoPoint_adjoint (R.pairB_quadratic ha)]

lemma anticommutation (ha : a ≤ d) :
    R.totalSpin * R.relativeSpin = -(R.relativeSpin * R.totalSpin) := by
  rw [totalSpin, relativeSpin, ← map_mul, ← map_mul, ← map_neg, pairZ, pairY]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    (R.pairA_quadratic ha).square, (R.pairB_quadratic ha).square]
  abel

lemma spin_square (ha : a ≤ d) :
    R.totalSpin * R.totalSpin + R.relativeSpin * R.relativeSpin =
      (((s : ℂ) + a) ^ 2) • 1 := by
  rw [totalSpin, relativeSpin, ← map_mul, ← map_mul, ← map_add, pairZ, pairY]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    (R.pairA_quadratic ha).square, (R.pairB_quadratic ha).square,
    map_add, map_sub, map_smul, map_one, halfWidth]
  push_cast
  module

lemma total_gap (ha₀ : 1 ≤ a) (ha : a < d) : AwayFromZero R.totalSpin := by
  intro v hv z hz
  by_contra! h
  have hu := R.pairZ_shift_unit ha₀ ha (z := z) h
  rw [← MulEquiv.isUnit_map flatten, map_sub, map_smul, map_one,
    ← Matrix.mulVec_injective_iff_isUnit] at hu
  apply hv
  apply hu
  rw [sub_mulVec, smul_mulVec, one_mulVec, mulVec_zero]
  exact sub_eq_zero.mpr hz

variable (ha₀ : 1 ≤ a) (ha : a < d) {x : ℝ} (h : |(x : ℂ).re| < 1)

lemma exchange_commutes :
    Commute (auxHom (ι × ι) (Fin d) (R.exchangeMatrix ha₀ ha h)) R.totalSpin :=
  (R.exchange_spec ha₀ ha h).total.flatten_eq

lemma exchange_transport :
    RelativeTransport (auxHom (ι × ι) (Fin d) (R.exchangeMatrix ha₀ ha h))
      R.totalSpin R.relativeSpin x := by
  have he := (R.exchange_difference ha₀ ha h).flatten_eq
  rw [map_mul, map_mul, map_add, map_sub, map_smul, map_one] at he
  exact he

lemma positive_relative :
    Stable (positiveSpan (R.exchangeMatrix ha₀ ha h)) R.pairY := by
  apply positiveSpan_flatten
  intro v μ hμ hv
  exact (R.exchange_transport ha₀ ha h).positive (R.exchange_commutes ha₀ ha h)
    (R.anticommutation ha.le) (R.total_hermitian ha.le) h (R.total_gap ha₀ ha) hμ hv

theorem exchange_posDef : (R.exchangeMatrix ha₀ ha h).PosDef := by
  apply positiveSpan_full (R.exchange_real ha₀ ha h)
  have h₀ := R.exchange_spec ha₀ ha h
  have hs : Stable (positiveSpan (R.exchangeMatrix ha₀ ha h)) R.pairZ :=
    positiveSpan_commute h₀.total
  have hd := R.positive_relative ha₀ ha h
  apply R.pair_joint
  · apply positiveSpan_mem (μ := 1) zero_lt_one
    rw [Complex.ofReal_one, one_smul, h₀.highest]
  · have h₁ := (hs.add hd).smul (1/2 : ℂ)
    rw [show (1/2 : ℂ) • (R.pairZ + R.pairY) = R.pairA by unfold pairZ pairY; module] at h₁
    exact h₁
  have h₂ := (hs.sub hd).smul (1/2 : ℂ)
  rw [show (1/2 : ℂ) • (R.pairZ - R.pairY) = R.pairB by unfold pairZ pairY; module] at h₂
  exact h₂

end Kpz.Profile.Scatter.RectangleModule
