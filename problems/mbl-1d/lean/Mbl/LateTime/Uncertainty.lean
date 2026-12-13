module

public import Mbl.LateTime.Trace

/-!
# A local variance bound in every energy eigenstate

A commutator has zero expectation in a stationary state. If it splits
into a multiple of a sign and an observable anticommuting with that
sign, their expectation values obey a sharp two-observable uncertainty
bound. This gives a variance estimate using only the local operator
norm of the second term.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U X Y Q : Matrix ι ι ℂ} {E : ι → ℝ} {L g : ℝ}

private lemma combination_square (hx : X * X = 1) (hc : X * Y = -(Y * X)) (c d : ℂ) :
    (c • X + d • Y) * (c • X + d • Y) =
      (c*c) • (1 : Matrix ι ι ℂ) + (d*d) • (Y*Y) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, hc, hx, smul_neg, mul_comm d c]
  abel

lemma expectation_combination (hX : X.IsHermitian) (hx : X * X = 1)
    (hY : Y.IsHermitian) (hy : ‖Y‖ ≤ L) (hc : X * Y = -(Y * X))
    (i : ι) (c d : ℝ) :
    (c * expectation X i + d * expectation Y i)^2 ≤ c^2 + d^2 * L^2 := by
  let : Nonempty ι := ⟨i⟩
  let P := (c:ℂ) • X + (d:ℂ) • Y
  have hp : P.IsHermitian :=
    (hX.smul (k := (c:ℂ)) (by simp [IsSelfAdjoint])).add
      (hY.smul (k := (d:ℂ)) (by simp [IsSelfAdjoint]))
  have he : P i i = ((c * expectation X i + d * expectation Y i : ℝ) : ℂ) := by
    simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, real_diagonal hX, real_diagonal hY]
  have hs := pow_le_pow_left₀ (norm_nonneg _) (entry_le_opNorm P i i) 2
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq ‖P‖, ← CStarRing.norm_star_mul_self,
    hp.star_eq] at hs
  unfold P at hs
  rw [combination_square hx hc] at hs
  refine hs.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← sq, ← sq, sq_abs, sq_abs, norm_one, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((norm_mul_le Y Y).trans
    (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hy _)) (sq_nonneg _)) _

theorem expectation_uncertainty (hX : X.IsHermitian) (hx : X * X = 1)
    (hY : Y.IsHermitian) (hy : ‖Y‖ ≤ L) (hc : X * Y = -(Y * X)) (i : ι) :
    expectation Y i ^ 2 ≤ L^2 * variance X i := by
  let p := L^2 * expectation X i ^ 2 + expectation Y i ^ 2
  have hh := expectation_combination hX hx hY hy hc i (L^2 * expectation X i) (expectation Y i)
  have hp : p * p ≤ L^2 * p := by unfold p; linarith only [hh]
  have hl : p ≤ L^2 := by
    by_cases h : 0 < p
    · exact le_of_mul_le_mul_right hp h
    · exact (not_lt.mp h).trans (sq_nonneg _)
  unfold p at hl
  rw [variance_sign hX hx]
  linarith only [hl]

lemma stationary_expectation (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : H * Q - Q * H = (g:ℂ) • X - Y) (i : ι) :
    expectation (coords U Y) i = g * expectation (coords U X) i := by
  have hh := coords_commutator_apply hU hE Q i i
  have hs : coords U ((g:ℂ) • X) = (g:ℂ) • coords U X := by
    rw [coords, coords, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, coords_sub, hs, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_self] at hh
  simp only [Complex.ofReal_zero, zero_mul] at hh
  unfold expectation
  rw [← sub_eq_zero.mp hh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem stationary_variance (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hX : X.IsHermitian) (hx : X * X = 1)
    (hY : Y.IsHermitian) (hy : ‖Y‖ ≤ L) (hc : X * Y = -(Y * X))
    (h : H * Q - Q * H = (g:ℂ) • X - Y) (i : ι) :
    g^2 / (g^2 + L^2) ≤ variance (coords U X) i := by
  have ha : coords U X * coords U Y = -(coords U Y * coords U X) := by
    rw [← coords_mul hU, ← coords_mul hU, hc]
    simp only [coords, Matrix.mul_neg, Matrix.neg_mul]
  have hu := expectation_uncertainty (coords_hermitian U hX) (coords_square hU hx)
    (coords_hermitian U hY) ((coords_norm hU Y).trans_le hy) ha i
  rw [stationary_expectation hU hE h i, mul_pow] at hu
  by_cases hp : 0 < g^2 + L^2
  · rw [div_le_iff₀ hp, variance_sign (coords_hermitian U hX) (coords_square hU hx)]
    rw [variance_sign (coords_hermitian U hX) (coords_square hU hx)] at hu
    linarith only [hu]
  · have hz : g^2 + L^2 = 0 := le_antisymm (not_lt.mp hp) (by positivity)
    rw [hz, div_zero]
    exact variance_nonneg (coords_hermitian U hX) i

end Mbl.LateTime
