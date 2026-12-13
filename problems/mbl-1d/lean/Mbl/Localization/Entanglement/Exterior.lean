module

public import Mbl.Localization.Entanglement.Purity

/-!
# Schmidt coefficients after reassembling the exterior states

An exterior index on each side labels a block of the full coefficient
matrix. Cauchy-Schwarz on each row gives a bound using a quadratic
average of the block norms. The amplitudes can even be correlated
between the two exteriors.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


namespace Exterior

open Mbl.Probability.Packet

variable {B C L R : Type*} [Fintype B] [Fintype C] [Fintype L] [Fintype R]
    [DecidableEq C] [DecidableEq R]

/-- Put a rectangular coefficient matrix in every block. -/
def assemble (X : B → C → Matrix L R ℂ) : Matrix (B × L) (C × R) ℂ :=
  Matrix.of fun i j => X i.1 j.1 i.2 j.2

omit [DecidableEq C] [DecidableEq R] in
lemma size_blocks (x : C × R → ℂ) :
    size x ^ 2 = ∑ c, size (fun j => x (c,j)) ^ 2 := by
  simp only [size_sq, Fintype.sum_prod_type]

omit [Fintype B] [Fintype L] [DecidableEq C] [DecidableEq R] in
lemma block_row (X : B → C → Matrix L R ℂ) (x : C × R → ℂ) (b : B) :
    (fun i => (assemble X *ᵥ x) (b,i)) =
      ∑ c, X b c *ᵥ (fun j => x (c,j)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, assemble, of_apply, Fintype.sum_prod_type,
    Finset.sum_apply]

omit [Fintype B] [DecidableEq C] in
lemma row_bound (X : B → C → Matrix L R ℂ) (x : C × R → ℂ) (b : B) :
    size (fun i => (assemble X *ᵥ x) (b,i)) ^ 2 ≤
      (∑ c, ‖X b c‖^2) * size x ^ 2 := by
  rw [block_row, size_blocks]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ
    (fun c => ‖X b c‖) (fun c => size (fun j => x (c,j))))
  apply pow_le_pow_left₀ (size_nonneg _)
  unfold size
  rw [WithLp.toLp_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun c _ =>
    l2_opNorm_mulVec (X b c) (WithLp.toLp 2 (fun j => x (c,j))))

/-- No factor depends on the number or dimension of the exterior states. -/
theorem contraction (X : B → C → Matrix L R ℂ) :
    ‖assemble X‖^2 ≤ ∑ b, ∑ c, ‖X b c‖^2 := by
  have hn : 0 ≤ ∑ b, ∑ c, ‖X b c‖^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) hn, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn, Finset.sum_mul]
  change size (assemble X *ᵥ x.ofLp)^2 ≤ _
  rw [size_blocks]
  exact sum_le_sum fun b _ => row_bound X x.ofLp b

/-- Exterior amplitudes multiply the coefficient matrices of the conditional states. -/
def weighted (w : B → C → ℂ) (X : B → C → Matrix L R ℂ) :=
  assemble (fun b c => w b c • X b c)

theorem weighted_square (w : B → C → ℂ) (X : B → C → Matrix L R ℂ) :
    ‖weighted w X‖^2 ≤ ∑ b, ∑ c, ‖w b c‖^2 * ‖X b c‖^2 := by
  simpa only [weighted, norm_smul, mul_pow] using
    contraction (fun b c => w b c • X b c)

theorem weighted_fourth {w : B → C → ℂ} (hw : ∑ b, ∑ c, ‖w b c‖^2 ≤ 1)
    (X : B → C → Matrix L R ℂ) :
    ‖weighted w X‖^4 ≤ ∑ b, ∑ c, ‖w b c‖^2 * ‖X b c‖^4 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ
    (fun a : B × C => ‖w a.1 a.2‖) (fun a => ‖w a.1 a.2‖ * ‖X a.1 a.2‖^2)
  simp only [Fintype.sum_prod_type, ← mul_assoc, ← sq, mul_pow, ← pow_mul] at hh
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (weighted_square w X) 2).trans (hh.trans ?_)
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) hw

omit [DecidableEq C] in
lemma product_weights {a : B → ℂ} {d : C → ℂ} (ha : ∑ b, ‖a b‖^2 = 1)
    (hd : ∑ c, ‖d c‖^2 = 1) : ∑ b, ∑ c, ‖a b * d c‖^2 = 1 := by
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, hd, mul_one, ha]

end Exterior

end Mbl.Localization.Entanglement
