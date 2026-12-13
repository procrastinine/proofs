import Kpz.Profile.ScatterEndpoint
import Kpz.Profile.ScatterFlatten

/-!
# Operator bounds for block contractions

Taking a physical block is compression between two isometries. This
bounds a charge contraction by the full operator norm, independently
of the size of the auxiliary register.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def columnInjection (p : κ → ι) : Matrix ι κ ℂ :=
  Matrix.of fun i j => if i = p j then 1 else 0

lemma column_right (p : κ → ι) (X : Matrix ι ι ℂ) (i : ι) (j : κ) :
    (X * columnInjection p) i j = X i (p j) := by
  simp [Matrix.mul_apply, columnInjection]

lemma column_compression (p q : κ → ι) (X : Matrix ι ι ℂ) :
    (columnInjection p)ᴴ * (X * columnInjection q) = X.submatrix p q := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [column_right]
  simp only [conjTranspose_apply, columnInjection, Matrix.of_apply,
    apply_ite star, star_zero, star_one, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true, submatrix_apply]

lemma column_injection_norm {p : κ → ι} (hp : Function.Injective p) :
    ‖columnInjection p‖ = 1 := by
  have he : (columnInjection p)ᴴ * columnInjection p = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [columnInjection, Matrix.one_apply, hp.eq_iff, eq_comm]
  have h := l2_opNorm_conjTranspose_mul_self (columnInjection p)
  rw [he, norm_one] at h
  nlinarith [norm_nonneg (columnInjection p)]

lemma norm_compression {p q : κ → ι} (hp : Function.Injective p) (hq : Function.Injective q)
    (X : Matrix ι ι ℂ) : ‖X.submatrix p q‖ ≤ ‖X‖ := by
  rw [← column_compression]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose, column_injection_norm hp, one_mul]
  exact (l2_opNorm_mul _ _).trans (by rw [column_injection_norm hq, mul_one])

lemma norm_coefficient (X : Matrix ι ι ℂ) (i j : ι) : ‖X i j‖ ≤ ‖X‖ := by
  let f (i : ι) (_ : Unit) := i
  have hf (i : ι) : Function.Injective (f i) := fun _ _ _ => Subsingleton.elim _ _
  have h : X.submatrix (f i) (f j) = X i j • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp [f]
  have hn := norm_compression (hf i) (hf j) X
  rwa [h, norm_smul, norm_one, mul_one] at hn

lemma norm_normalized_trace (X : Matrix ι ι ℂ) : ‖tauA X‖ ≤ ‖X‖ := by
  rw [tauA, norm_mul, norm_inv, Complex.norm_natCast, Matrix.trace]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum
    (fun i _ => norm_coefficient X i i))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

lemma norm_block (X : Matrix κ κ (Matrix ι ι ℂ)) (i j : κ) :
    ‖X i j‖ ≤ ‖flatten X‖ :=
  norm_compression (p := fun x : ι => (x,i)) (q := fun x : ι => (x,j))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h) (flatten X)

lemma norm_contract (q : Matrix κ κ ℂ) (X : Matrix κ κ (Matrix ι ι ℂ)) :
    ‖contract q X‖ ≤ (Fintype.card κ : ℝ)^2 * ‖q‖ * ‖flatten X‖ := by
  have he (i j : κ) : ‖q i j • X j i‖ ≤ ‖q‖ * ‖flatten X‖ := by
    rw [norm_smul]
    exact mul_le_mul (norm_coefficient q i j) (norm_block X j i) (norm_nonneg _) (norm_nonneg _)
  unfold contract
  refine ((norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => he i j))).trans ?_
  rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Kpz.Profile.Scatter
