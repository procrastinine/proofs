import Kpz.ThermalCurrent.Lower

/-!
# The adjoint register in a Gibbs renewal expansion

The Hilbert norm on the register is weighted by its stationary state.
A single block length with a strictly positive Schwarz defect suffices
to control the resolvent, even if the other lengths have no gap and the
transition is not reversible. The spectral phase is included in E.
-/

noncomputable section

open scoped InnerProductSpace

namespace Kpz.ThermalCurrent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- At length n, A x n is the stationary expectation of the image of
x* x, whereas E n x is the image of x, including a scalar phase.
The parameter w is the square of the rapidity. The inequality at
length one already includes the probability of a singleton. -/
structure Renewal (P : H →ₗ[ℂ] H) (w D : ℝ) where
  p : ℕ → ℝ
  E : ℕ → H → H
  A : H → ℕ → ℝ
  nonneg : ∀ n, 0 ≤ p n
  prob : HasSum p 1
  average : ∀ x, HasSum (fun n => (p n : ℂ) • E n x) (P x)
  stationary : ∀ x, HasSum (fun n => p n * A x n) (‖x‖^2)
  schwarz : ∀ x n, ‖E n x‖^2 ≤ A x n
  defect : ∀ x, 2 * ‖x‖^2 ≤ D * w * (p 1 * (A x 1 - ‖E 1 x‖^2))

namespace Renewal

variable {P : H →ₗ[ℂ] H} {w D : ℝ} (R : Renewal P w D)

include R in
theorem accretive (hw : 0 < w) (hd : 0 < D) (x : H) :
    ‖x‖^2 ≤ D * w * (⟪x,x - P x⟫_ℂ).re := by
  let gap (n : ℕ) := R.p n * ‖x‖^2 + R.p n * R.A x n -
    2 * (R.p n * (⟪x,R.E n x⟫_ℂ).re)
  have hsum : HasSum gap (2 * (⟪x,x - P x⟫_ℂ).re) := by
    have h : HasSum (fun n => R.p n * (⟪x,R.E n x⟫_ℂ).re) (⟪x,P x⟫_ℂ).re := by
      have ht := ((R.average x).mapL (innerSL ℂ x)).mapL Complex.reCLM
      simpa [inner_smul_right] using ht
    have hg := ((R.prob.mul_right (‖x‖^2)).add (R.stationary x)).sub (h.mul_left 2)
    have self : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [inner_sub_right, Complex.sub_re,self]
    convert hg using 1
    ring
  have hgap (n : ℕ) : R.p n * (R.A x n - ‖R.E n x‖^2) ≤ gap n := by
    have ht : 2 * (⟪x,R.E n x⟫_ℂ).re ≤ ‖x‖^2 + ‖R.E n x‖^2 := by
      have : (⟪x,R.E n x⟫_ℂ).re ≤ ‖x‖ * ‖R.E n x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      nlinarith [sq_nonneg (‖x‖ - ‖R.E n x‖)]
    unfold gap
    linarith [mul_le_mul_of_nonneg_left ht (R.nonneg n)]
  have hle : gap 1 ≤ 2 * (⟪x,x - P x⟫_ℂ).re := by
    simpa using sum_le_hasSum ({1} : Finset ℕ) (fun n _ =>
      (mul_nonneg (R.nonneg n) (sub_nonneg.mpr (R.schwarz x n))).trans (hgap n)) hsum
  linarith [R.defect x, mul_le_mul_of_nonneg_left ((hgap 1).trans hle)
    (show 0 ≤ D * w by positivity)]

include R in
theorem bound (hw : 0 < w) (hd : 0 < D) (x : H) :
    ‖x‖ ≤ D * ‖(w:ℂ) • (x - P x)‖ := by
  by_cases h : x = 0
  · simp [h]
  rw [norm_smul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  have ht : (⟪x,x - P x⟫_ℂ).re ≤ ‖x‖ * ‖x - P x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  rw [← sq]
  refine (R.accretive hw hd x).trans ?_
  exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ D * w by positivity)).trans (by ring_nf; rfl)

include R in
/-- In finite dimension the inverse in et:eq:14 exists on the entire
adjoint space. The estimate is independent of its dimension. -/
theorem resolvent [FiniteDimensional ℂ H] (hw : 0 < w) (hd : 0 < D) (y : H) :
    ∃! x : H, x - P x = y ∧ ‖x‖ ≤ D * w * ‖y‖ := by
  let T := LinearMap.id (R := ℂ) (M := H) - P
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    change x - P x = 0 at hx
    have h := R.bound hw hd x
    simpa [hx] using h
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi y
  change x - P x = y at hx
  have h := R.bound hw hd x
  rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, ← mul_assoc] at h
  exact ⟨x,⟨hx,h⟩,fun z hz => hi (hz.1.trans hx.symm)⟩

end Renewal

end Kpz.ThermalCurrent
