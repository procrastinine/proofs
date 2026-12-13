module

public import Quench.Matrices.GramDecay

/-!
# Bilinear and diagonal bounds for a normalized transfer

The weighted Cauchy–Schwarz estimate ignores the leading eigenvalue
when the first vector is orthogonal to its eigenvector. No sign
assumption on the spin observables is needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}

namespace Gram

variable (h : Gram A)

theorem parseval (x : X → ℝ) : ∑ i, (x ⬝ᵥ h.unit i)^2 = x ⬝ᵥ x := by
  conv_rhs => rhs; rw [← h.basis x]
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, sq]

theorem quadratic (x : X → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, h.root i * (x ⬝ᵥ h.unit i)^2 := by
  conv_lhs => rhs; rhs; rw [← h.basis x]
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, h.eigen, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

end Gram

namespace Peak

variable (P : Peak A)

theorem rayleigh (x : X → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ P.high * (x ⬝ᵥ x) := by
  rw [P.gram.quadratic, ← P.gram.parseval, Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (P.largest i) (sq_nonneg _)

theorem power_form (j : ℕ) (x y : X → ℝ) :
    x ⬝ᵥ (P.normalized^j *ᵥ y) =
      ∑ i, P.ratio i^j * ((x ⬝ᵥ P.vector i) * (y ⬝ᵥ P.vector i)) := by
  conv_lhs => rhs; rhs; rw [← P.gram.basis y]
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, eigen_power (P.eigen i), dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, vector]
  ring

variable {F G : ℝ} {x y : X → ℝ} {f g : X → ℝ}

theorem absolute_sum (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hx : x ⬝ᵥ x ≤ F^2) (hy : y ⬝ᵥ y ≤ G^2) :
    (∑ i, |x ⬝ᵥ P.vector i| * |y ⬝ᵥ P.vector i|) ≤ F*G := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => |x ⬝ᵥ P.vector i|) (fun i => |y ⬝ᵥ P.vector i|)
  simp only [sq_abs, vector, P.gram.parseval] at h
  refine le_of_sq_le_sq ?_ (mul_nonneg hF hG)
  rw [mul_pow]
  exact h.trans (mul_le_mul hx hy (sum_nonneg fun _ _ => mul_self_nonneg _) (sq_nonneg _))

theorem power_form_bound (j : ℕ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hx : x ⬝ᵥ x ≤ F^2) (hy : y ⬝ᵥ y ≤ G^2) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ i, x ⬝ᵥ P.vector i ≠ 0 → P.ratio i^j ≤ r) :
    |x ⬝ᵥ (P.normalized^j *ᵥ y)| ≤ r * (F*G) := by
  rw [P.power_form]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (P.absolute_sum hF hG hx hy) hr))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : x ⬝ᵥ P.vector i = 0
  · simp [h]
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (P.ratio_nonneg i) j)]
  exact mul_le_mul_of_nonneg_right (hw i h) (by positivity)

theorem contraction (j : ℕ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hx : x ⬝ᵥ x ≤ F^2) (hy : y ⬝ᵥ y ≤ G^2) :
    |x ⬝ᵥ (P.normalized^j *ᵥ y)| ≤ F*G := by
  simpa only [one_mul] using P.power_form_bound j hF hG hx hy zero_le_one
    (fun i _ => pow_le_one₀ (P.ratio_nonneg i) (P.ratio_le i))

theorem centred_bound {j n : ℕ} (hn : 0 < n) {r : ℝ} (hr : P.excess n ≤ r)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hx : x ⬝ᵥ x ≤ F^2) (hy : y ⬝ᵥ y ≤ G^2)
    (hc : x ⬝ᵥ P.vector P.index = 0) :
    |x ⬝ᵥ (P.normalized^j *ᵥ y)| ≤ r^(j/n) * (F*G) := by
  refine P.power_form_bound j hF hG hx hy (pow_nonneg ((P.excess_nonneg _).trans hr) _)
    (fun i hi => ?_)
  by_cases hl : n ≤ j
  · exact (P.one_tail (i := i) (fun h => hi (h.symm ▸ hc)) j).trans (P.excess_bound hr hn hl)
  rw [Nat.div_eq_of_lt (not_le.mp hl), pow_zero]
  exact pow_le_one₀ (P.ratio_nonneg i) (P.ratio_le i)

theorem diagonal_norm (hf : ∀ i, |f i| ≤ F) (hv : x ⬝ᵥ x = 1) :
    (diagonal f *ᵥ x) ⬝ᵥ (diagonal f *ᵥ x) ≤ F^2 := by
  conv_rhs => rw [← mul_one (F^2), ← hv, dotProduct, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec_diagonal]
  rw [← sq, mul_pow, ← sq]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hf i).trans (le_abs_self _))) (sq_nonneg _)

theorem sandwich (j : ℕ) (i : X) (f g : X → ℝ) :
    P.vector i ⬝ᵥ ((diagonal f * P.normalized^j * diagonal g) *ᵥ P.vector i) =
      (diagonal f *ᵥ P.vector i) ⬝ᵥ (P.normalized^j *ᵥ (diagonal g *ᵥ P.vector i)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, diagonal_transpose]

theorem sandwich_bound (j : ℕ) (i : X) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, |f i| ≤ F) (hg : ∀ i, |g i| ≤ G) :
    |P.vector i ⬝ᵥ ((diagonal f * P.normalized^j * diagonal g) *ᵥ P.vector i)| ≤ F*G := by
  rw [P.sandwich]
  exact P.contraction j hF hG (diagonal_norm hf (P.gram.norm i))
    (diagonal_norm hg (P.gram.norm i))

end Peak

end Quench.Heat
