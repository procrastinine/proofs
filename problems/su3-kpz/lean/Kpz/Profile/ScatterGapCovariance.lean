import Kpz.Profile.ScatterGapAverage
import Kpz.Profile.ScatterSiteAction
import Kpz.Profile.ScatterBuffer

/-!
# Covariance under the empty-site channel

A gate that commutes with the simultaneous register and site action
defines a channel that intertwines register commutators. Applying the
averaged channel to all entries of an adjoint tensor thus gives a
tensor of the same type.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate

namespace Kpz.Profile.Scatter.Gap

open Casimir Cut Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {S X : Tensor ι d}

lemma ptrS_flatten (A : Tensor ι d) :
    ptrS (flatten A) = (d:ℂ)⁻¹ • ∑ i, A i i := by
  ext i j
  simp only [ptrS, Fintype.card_fin, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

lemma ptrS_star (M : Matrix (ι × Fin d) (ι × Fin d) ℂ) :
    (ptrS M)ᴴ = ptrS Mᴴ := by
  ext i j
  simp [ptrS, star_sum]

lemma ptrS_total (S : Tensor ι d) (i j : Fin d) (M : Matrix (ι × Fin d) (ι × Fin d) ℂ) :
    ptrS (adM (totalAction S i j) M) = adM (S i j) (ptrS M) := by
  obtain ⟨A,rfl⟩ := flatten.surjective M
  rw [total_flatten, adM_apply'', ← map_mul, ← map_mul, ← map_sub,
    ptrS_flatten, ptrS_flatten, map_smul, adM_apply'', Matrix.mul_sum, Matrix.sum_mul,
    Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal,
    Recovery.unit_left, Recovery.unit_right, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true, add_sub_add_right_eq_sub]

lemma total_aux (S : Tensor ι d) (i j : Fin d) (M : Matrix ι ι ℂ) :
    adM (totalAction S i j) (auxHom ι (Fin d) M) = auxHom ι (Fin d) (adM (S i j) M) := by
  rw [totalAction, diagonalAction_apply, adM_apply'', adM_apply'', Matrix.add_mul,
    Matrix.mul_add, aux_site_comm, add_sub_add_right_eq_sub, map_sub,
    map_mul, map_mul]

variable (G : Gate ι d)

def channelLinear : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := averageChannel G
  map_add' A B := by rw [averageChannel, averageChannel, averageChannel, G.Phi_add,
    add_add_add_comm A B, smul_add]
  map_smul' c A := by
    rw [averageChannel, averageChannel, G.Phi_smul, ← smul_add, smul_comm]
    rfl

abbrev channelTensor (X : Tensor ι d) : Tensor ι d := Matrix.of fun i j => channelLinear G (X i j)

lemma channel_adjoint (A : Matrix ι ι ℂ) :
    (channelLinear G A)ᴴ = channelLinear G Aᴴ := by
  change (averageChannel G A)ᴴ = averageChannel G Aᴴ
  rw [average_formula, average_formula, ptrS_star, conjTranspose_smul, conjTranspose_add,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_auxHom,
    Matrix.mul_assoc]
  simp

lemma channel_bracket (h : Brackets S (gateTensor G)) (i j : Fin d) (A : Matrix ι ι ℂ) :
    adM (S i j) (channelLinear G A) = channelLinear G (adM (S i j) A) := by
  have h₁ := total_commute h i j
  rw [gateTensor, AlgEquiv.apply_symm_apply] at h₁
  have h₂ := unitary_commute_adjoint h₁ G.unit_left
  have h₃ : adM (totalAction S i j) G.R = 0 := sub_eq_zero.mpr h₁.eq
  have h₄ : adM (totalAction S i j) G.Rᴴ = 0 := sub_eq_zero.mpr h₂.eq
  change adM _ (averageChannel G A) = averageChannel G _
  rw [average_formula, average_formula, ← ptrS_total, map_smul, map_add, ad_leibniz,
    ad_leibniz, h₃, h₄, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, total_aux]

lemma Covariant.channel (h : Covariant S X) (hw : Brackets S (gateTensor G)) :
    Covariant S (channelTensor G X) := by
  constructor
  · intro i j k l
    change adM (S i j) (channelLinear G (X k l)) = _
    rw [channel_bracket G hw, adM_apply'', h.action, map_sub]
    split_ifs <;> simp only [channelTensor, Matrix.of_apply, map_zero]
  · simp only [channelTensor, Matrix.of_apply, ← map_sum, h.zero, map_zero]
  apply Matrix.ext
  intro i j
  change (channelLinear G (X j i))ᴴ = channelLinear G (X i j)
  rw [channel_adjoint, show (X j i)ᴴ = X i j from congrArg (fun Y => Y i j) h.adj]

end Kpz.Profile.Scatter.Gap
