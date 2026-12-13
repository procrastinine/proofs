import Kpz.Profile.ScatterGapCommutator

/-!
# Squared norms of block matrices and site commutators
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

/-- Total squared norm of all block commutators, without a normalization
by the dimension of either of the two sites. -/
def energy (W X : Tensor ι d) :=
  ∑ p : Index d, ∑ q : Index d, hn (deriv W X p q)^2

lemma energy_nonneg (W X : Tensor ι d) : 0 ≤ energy W X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma energy_blocks (W X : Tensor ι d) :
    energy W X = ∑ a, ∑ b, ∑ c, ∑ f, hn (adM (W a b) (X c f))^2 := by
  simp only [energy, Fintype.sum_prod_type, deriv, block]

lemma Covariant.entry_adjoint (hx : Covariant S X) (c f : Fin d) : (X c f)ᴴ = X f c :=
  congrArg (fun M => M f c) hx.adj

lemma Covariant.adjoint_energy (hx : Covariant S X) (W : Tensor ι d) :
    energy Wᴴ X = energy W X := by
  simp only [energy_blocks, conjTranspose_apply, star_eq_conjTranspose]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_
  rw [← hn_adjoint, adjoint_ad, hx.entry_adjoint, conjTranspose_conjTranspose,
    ad_antisymm, hn_neg]

lemma Tensor.left_mass (U V : Tensor ι d) :
    mass (U*V) ≤ ‖flatten U‖^2 * mass V := by
  rw [← flatten_energy, map_mul, ← flatten_energy, ← mul_pow]
  exact pow_le_pow_left₀ (hn_nonneg _) (left_hn _ _) 2

lemma Tensor.right_mass (U V : Tensor ι d) :
    mass (U*V) ≤ mass U * ‖flatten V‖^2 := by
  rw [← flatten_energy, map_mul, ← flatten_energy, ← mul_pow]
  exact pow_le_pow_left₀ (hn_nonneg _) (right_hn _ _) 2

lemma Tensor.scalar_mass (Y : Matrix ι ι ℂ) :
    mass (scalar (Fin d) Y) = d * hn Y^2 := by
  have h : hn (0 : Matrix ι ι ℂ) = 0 := by simp [hn]
  simp [mass, scalar_apply, diagonal_apply, apply_ite hn, h, ite_pow]

lemma Tensor.left_columns (U : Tensor ι d) (Y : Matrix ι ι ℂ) :
    (∑ i, ∑ j, hn (U i j * Y)^2) ≤ d * ‖flatten U‖^2 * hn Y^2 := by
  have he := Tensor.left_mass U (scalar (Fin d) Y)
  rw [Tensor.scalar_mass] at he
  simp only [mass,scalar_right] at he
  exact he.trans_eq (by ring)

lemma Tensor.right_columns (U : Tensor ι d) (Y : Matrix ι ι ℂ) :
    (∑ i, ∑ j, hn (Y * U i j)^2) ≤ d * ‖flatten U‖^2 * hn Y^2 := by
  have he := Tensor.right_mass (scalar (Fin d) Y) U
  rw [Tensor.scalar_mass] at he
  simp only [mass,scalar_left] at he
  exact he.trans_eq (by ring)

lemma sub_sq (A B : Matrix ι ι ℂ) : hn (A-B)^2 ≤ 2*hn A^2 + 2*hn B^2 := by
  refine (pow_le_pow_left₀ (hn_nonneg _) (sub_hn A B) 2).trans ?_
  nlinarith only [sq_nonneg (hn A - hn B)]

lemma add_sq (A B : Matrix ι ι ℂ) : hn (A+B)^2 ≤ 2*hn A^2 + 2*hn B^2 := by
  simpa only [sub_neg_eq_add, hn_neg] using sub_sq A (-B)

lemma sum_sq (A : Fin d → Matrix ι ι ℂ) :
    hn (∑ i, A i)^2 ≤ d * ∑ i, hn (A i)^2 := by
  refine (pow_le_pow_left₀ (hn_nonneg _) (hn_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℝ)) (fun i => hn (A i))

end Kpz.Profile.Scatter.Gap
