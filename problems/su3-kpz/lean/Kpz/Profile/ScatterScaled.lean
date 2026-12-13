import Kpz.Profile.ScatterCoherent
import Kpz.Profile.ScatterCompression
import Kpz.Profile.ScatterTwoEigenvalues
import Kpz.Profile.ScatterLines

/-!
# Rounding and scaling the rectangular module

For a row of macroscopic length r, the integral width is the floor of
N r. The generator divided by N has a scalar square even before taking
the limit. The coherent symbol keeps both finite shifts, and contracting
with a traceless charge cancels the shift proportional to the identity.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a : ℕ} [NeZero d] {N : ℝ} {l : RowLabel}
  (R : RectangleModule ι d a (width N l)) (ha : a ≤ d)

def scaled : Rectangle ι (Fin d) N l where
  height := a
  height_le := by simpa using ha
  Z := (N : ℂ)⁻¹ • R.centered
  quadratic := by
    constructor
    · intro i j
      rw [Matrix.smul_apply, conjTranspose_smul, (R.centered_quadratic ha).herm]
      simp
    rw [smul_mul_smul_comm, (R.centered_quadratic ha).square, smul_smul]
    congr 1
    unfold halfWidth rounded width
    push_cast
    ring

lemma scaled_charge {q : Matrix (Fin d) (Fin d) ℂ} (htr : trace q = 0) :
    contract q (R.scaled ha).Z = (N : ℂ)⁻¹ • R.action q := by
  change contract q ((N : ℂ)⁻¹ • R.centered) = _
  rw [centered, contract_smul, contract_sub, contract_smul, contract_one, htr, zero_smul,
    smul_zero, sub_zero]
  rfl

lemma scaled_moment {P : Plane (Fin d)} (hp : P ∈ orbit (firstBlock d a)) :
    (R.scaled ha).moment R.frame P P := by
  unfold Rectangle.moment
  ext i j
  simp only [Coherent.expectation, of_apply, scaled, centered, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.mul_smul, Matrix.mul_sub, trace_smul, trace_sub, smul_eq_mul,
    R.frame_moment hp, spinMean, spin, Matrix.add_apply]
  by_cases h : i = j
  · subst j
    simp only [Matrix.one_apply_eq]
    rw [Matrix.mul_one, R.frame.tr, rounded, width]
    push_cast
    ring
  simp only [Matrix.one_apply_ne h]
  rw [Matrix.mul_zero, trace_zero, rounded, width]
  push_cast
  ring

lemma scaled_moment_ae :
    ∀ᵐ P ∂orbitLaw (firstBlock d a), (R.scaled ha).moment R.frame P P :=
  (orbitLaw_supported _).mono fun _ hp => R.scaled_moment ha hp

lemma scaled_factor (hN : 0 < N) (z : ℂ) :
    (R.scaled ha).factor z =
      (N : ℂ)⁻¹ • spectralFactor R.centered ((N * l.v : ℝ) : ℂ) ((N : ℂ) * z) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Rectangle.factor, scaled, spectralFactor, Complex.ofReal_mul,
    ← mul_add, smul_add, smul_smul, inv_mul_cancel_left₀ hn, mul_comm Complex.I]

end Kpz.Profile.Scatter.RectangleModule
