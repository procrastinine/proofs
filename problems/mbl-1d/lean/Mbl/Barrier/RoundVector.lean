module

public import Mbl.Probability.Quasimode
public import Mbl.Grain.Filter
public import Mbl.Memory.Bounds
public import Mbl.Memory.Sign

/-!
# Rounding an approximate conserved sign on each eigenvector

Assume that all approximate eigenvectors at a common energy have
similar expectations of a measured operator T. A nearby involution Q
must have a definite sign on each energy eigenvector up to a small
error. Otherwise the component with the opposite sign would give a
second approximate eigenvector violating the test.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Probability Mbl.Probability.Packet Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

omit [DecidableEq ι] in
lemma size_zero : size (0 : ι → ℂ) = 0 := norm_zero

lemma expect_near (hx : size x = 1) (h : ‖Q-T‖ ≤ 1/4) {s : ℝ}
    (he : Q *ᵥ x = (s : ℂ) • x) :
    |(elem x T x).re - s| ≤ 1/4 := by
  have hn := (elem_bound (T-Q) x x)
  have hd : elem x (T-Q) x = elem x T x - s := by
    simp only [elem, sub_mulVec, dotProduct_sub, he, dotProduct_smul, dot_self, hx,
      Complex.ofReal_one, one_pow, smul_eq_mul, mul_one]
  rw [hd, hx, norm_sub_rev T Q] at hn
  have hl := (Complex.abs_re_le_norm _).trans hn
  rw [Complex.sub_re, Complex.ofReal_re] at hl
  rw [mul_one, mul_one] at hl
  exact hl.trans h

lemma opposite_component {s : ℝ} (hs : s*s = 1) (hq : Q * Q = 1) :
    Q *ᵥ (Q *ᵥ x - (s:ℂ) • x) = ((-s:ℝ):ℂ) • (Q *ᵥ x - (s:ℂ) • x) := by
  rw [mulVec_sub, mulVec_mulVec, hq, one_mulVec, mulVec_smul, Complex.ofReal_neg,
      neg_smul, smul_sub, smul_smul, ← Complex.ofReal_mul, hs, Complex.ofReal_one, one_smul]
  abel

omit [DecidableEq ι] in
lemma opposite_residual (Q : Matrix ι ι ℂ) (s : ℝ) {e : ℝ}
    (he : H *ᵥ x = (e:ℂ) • x) :
    H *ᵥ (Q *ᵥ x - (s:ℂ) • x) - (e:ℂ) • (Q *ᵥ x - (s:ℂ) • x) =
      (H * Q - Q * H) *ᵥ x := by
  rw [mulVec_sub, mulVec_smul, smul_sub, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    he, mulVec_smul, smul_comm (s:ℂ) (e:ℂ)]
  abel

/-- The sign is determined by the measured expectation. Any residual
in the other part would be resolved by the same test. -/
theorem eigenvector_round (hw : 0 < w) (hv : ¬ QuasiVisible H T w (1/4))
    (hq : Q * Q = 1) (hc : ‖Q-T‖ ≤ 1/4)
    (hx : size x = 1) {e : ℝ} (he : H *ᵥ x = (e:ℂ) • x) :
    size (Q *ᵥ x - (nearestSign (elem x T x).re : ℂ) • x) ≤ ‖H * Q - Q * H‖ / w := by
  let s := nearestSign (elem x T x).re
  let y := Q *ᵥ x - (s:ℂ) • x
  change size y ≤ _
  by_contra! hg
  have hy : y ≠ 0 := by
    intro hy
    rw [hy, size_zero] at hg
    exact (not_lt_of_ge (by positivity)) hg
  have hres : size (H *ᵥ y - (e : ℂ) • y) ≤ w * size y := by
    unfold y
    rw [opposite_residual Q s he]
    apply (size_mulVec _ _).trans
    rw [hx, mul_one, mul_comm w]
    exact ((div_lt_iff₀ hw).mp hg).le
  have hop : Q *ᵥ normalized y = ((-s : ℝ):ℂ) • normalized y := by
    rw [normalized, mulVec_smul, show Q *ᵥ y = _ from opposite_component (nearestSign_sq _) hq,
      smul_comm]
  have hnear := expect_near (size_normalized hy) hc hop
  have hqv := quasi_ratio hv e x (normalized y) hx
    (by intro h; have hn := size_normalized hy; rw [h,size_zero] at hn; norm_num at hn)
    (by rw [he, sub_self, size_zero]; exact hw.le)
    (by rw [size_normalized hy, mul_one]; exact normalized_residual hy hres)
  rw [size_normalized hy, one_pow, div_one] at hqv
  unfold s nearestSign at hnear
  split at hnear <;> linarith [abs_lt.mp hqv |>.1, abs_lt.mp hqv |>.2,
    abs_le.mp hnear |>.1, abs_le.mp hnear |>.2]

end Mbl.Barrier
