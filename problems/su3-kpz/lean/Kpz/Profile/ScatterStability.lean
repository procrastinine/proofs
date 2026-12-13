import Kpz.Profile.ScatterLax

/-!
# Stability of a two-row factorization

The last plane is determined by the kernel at its lower root. Its
distance to an approximate plane is estimated by evaluating the product
there. The coefficient of `z` then determines the other plane. In
particular the stability estimate needs just two matrix tests.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] (a b : RowLabel)

/-- The reordered product at the lower root of the last label `a`. -/
def value (P Q : Matrix d d ℂ) : Matrix d d ℂ :=
  b.factor Q a.lower * a.factor P a.lower

/-- Coefficient of `z` in the reordered product, symmetric in its two factors. -/
def slope (P Q : Matrix d d ℂ) : Matrix d d ℂ := b.factor Q 0 + a.factor P 0

lemma pair_expansion (P Q : Matrix d d ℂ) (z : ℂ) :
    b.factor Q z * a.factor P z =
      (z ^ 2) • (1 : Matrix d d ℂ) + z • slope a b P Q + b.factor Q 0 * a.factor P 0 := by
  rw [b.factor_linear Q z, a.factor_linear P z, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, sq, slope, smul_add]
  abel

variable {P Q P' Q' : Matrix d d ℂ}

lemma slope_eq_of_product
    (he : ∀ z, b.factor Q z * a.factor P z = a.factor P' z * b.factor Q' z) :
    slope a b P Q = slope a b P' Q' := by
  have h := he 1
  rw [pair_expansion a b P Q 1, pair_expansion b a Q' P' 1, he 0, add_left_inj, add_right_inj, one_smul,
    one_smul] at h
  exact h.trans (add_comm _ _)

lemma last_plane_component (hQ : IsStarProjection Q)
    (hP' : IsStarProjection P') (P Q' : Matrix d d ℂ) :
    |b.v - a.v| * (a.r * hn ((1 - P) * P')) ≤ hn (value a b P Q - value a b P' Q') := by
  have he : (value a b P Q - value a b P' Q') * P' =
      b.factor Q a.lower * (a.factor P a.lower * P') := by
    rw [Matrix.sub_mul, value, value, Matrix.mul_assoc, Matrix.mul_assoc (b.factor Q' a.lower),
      a.kill_plane hP', Matrix.mul_zero, sub_zero]
  have h := (a.separated_bound b hQ (a.factor P a.lower * P')).trans
    ((congrArg hn he.symm).trans_le (show hn ((value a b P Q - value a b P' Q') * P') ≤ _
      from project_right_le hP' _))
  rw [a.factor_lower, Matrix.smul_mul, hn_smul, norm_sub_rev, a.norm_gap] at h
  exact h

/-- Estimating the two off-diagonal blocks in opposite directions
also works for planes of unequal ranks. -/
lemma last_plane (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hP' : IsStarProjection P') (hQ' : IsStarProjection Q') :
    |b.v - a.v| * (a.r * hn (P - P')) ≤ 2 * hn (value a b P Q - value a b P' Q') := by
  have he : hn (P - P') ≤ hn ((1 - P) * P') + hn ((1 - P') * P) := by
    have hh : (1 - P')ᴴ = 1 - P' := hP'.one_sub.isSelfAdjoint
    have hp : Pᴴ = P := hP.isSelfAdjoint
    have hi : P - P' = -((1 - P) * P') + ((1 - P') * P)ᴴ := by
      rw [conjTranspose_mul, hh, hp, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul]
      abel
    rw [hi]
    exact (hn_add_le _ _).trans_eq (by rw [hn_neg, hn_adjoint])
  have he' := last_plane_component a b hQ' hP P' Q
  rw [← hn_neg (value a b P' Q' - value a b P Q), neg_sub] at he'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he a.positive.le)
    (abs_nonneg _)).trans ?_
  rw [mul_add, mul_add, two_mul]
  exact add_le_add (last_plane_component a b hQ hP' P Q') he'

lemma first_plane (P Q P' Q' : Matrix d d ℂ) :
    b.r * hn (Q - Q') ≤ hn (slope a b P Q - slope a b P' Q') + a.r * hn (P - P') := by
  rw [← b.hn_factor_sub Q Q' 0, ← a.hn_factor_sub P P' 0]
  have he : b.factor Q 0 - b.factor Q' 0 =
      slope a b P Q - slope a b P' Q' + -(a.factor P 0 - a.factor P' 0) := by
    unfold slope
    abel
  rw [he]
  exact (hn_add_le _ _).trans_eq (by rw [hn_neg])

private lemma scale_out {B s e t : ℝ} (hB : 0 ≤ B) (hs : 1 ≤ B * s)
    (ht : 0 ≤ t) (he : s * t ≤ e) : t ≤ B * e := by
  calc
    _ = 1 * t := (one_mul _).symm
    _ ≤ B * s * t := mul_le_mul_of_nonneg_right hs ht
    _ ≤ B * e := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hB

/-- At large rapidity separation the first matrix test grows linearly
in the separation. Its inverse conditioning cancels that growth. -/
def rootScale := max 1 |b.v - a.v|

lemma rootScale_one : 1 ≤ rootScale a b := le_max_left _ _

lemma rootScale_pos : 0 < rootScale a b := zero_lt_one.trans_le (rootScale_one _ _)

lemma rootScale_bound {B : ℝ} (hB : 1 ≤ B) (hgap : 1 ≤ B * |b.v - a.v|) :
    rootScale a b ≤ B * |b.v - a.v| :=
  max_le hgap (le_mul_of_one_le_left (abs_nonneg _) hB)

/-- Squared distance in the sum metric. The inverse widths and inverse
rapidity separation may grow with `B`. The coefficient is independent of
the Hilbert space dimension. -/
theorem pair_stability {B : ℝ} (hB : 1 ≤ B)
    (ha : 1 ≤ B * a.r) (hb : 1 ≤ B * b.r) (hgap : 1 ≤ B * |b.v - a.v|)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hP' : IsStarProjection P') (hQ' : IsStarProjection Q') :
    (hn (P - P') + hn (Q - Q')) ^ 2 ≤
      32 * B ^ 4 * ((hn (value a b P Q - value a b P' Q') / rootScale a b) ^ 2 +
        hn (slope a b P Q - slope a b P' Q') ^ 2) := by
  let e := hn (value a b P Q - value a b P' Q') / rootScale a b
  let t := hn (slope a b P Q - slope a b P' Q')
  have h₀ : 0 ≤ B := by linarith
  have ht : 0 ≤ t := hn_nonneg _
  have he : a.r * hn (P - P') ≤ B * (2 * e) := by
    unfold e
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (rootScale_pos a b), mul_comm]
    exact (mul_le_mul_of_nonneg_right (rootScale_bound a b hB hgap)
      (mul_nonneg a.positive.le (hn_nonneg _))).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (last_plane a b hP hQ hP' hQ') h₀)
  have h₁ := scale_out h₀ ha (hn_nonneg _) he
  have h₂ := scale_out h₀ hb (hn_nonneg _)
    ((first_plane a b P Q P' Q').trans (add_le_add le_rfl he))
  have hsum : hn (P - P') + hn (Q - Q') ≤ B ^ 2 * (4 * e + t) := by
    refine (add_le_add h₁ h₂).trans ?_
    change B * (B * (2 * e)) + B * (t + B * (2 * e)) ≤ _
    nlinarith only [mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr hB)) ht]
  calc
    _ ≤ (B ^ 2 * (4 * e + t)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (hn_nonneg _) (hn_nonneg _)) hsum 2
    _ ≤ B ^ 4 * (32 * (e ^ 2 + t ^ 2)) := by
      rw [mul_pow, ← pow_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [sq_nonneg (4 * e - t), sq_nonneg t]
    _ = _ := by
      change B ^ 4 * (32 * (e ^ 2 + t ^ 2)) = 32 * B ^ 4 * (e ^ 2 + t ^ 2)
      ring

end Kpz.Profile.Scatter
