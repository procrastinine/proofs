import Kpz.Profile.ScatterOrbitEmbedding
import Kpz.Profile.ScatterPairMetric

/-!
# Equal labels in possibly different matrix realizations

Two rectangular modules with equal labels have the same highest
vector moments. An isometry intertwining their generators therefore
transfers the two-register spectral gap between realizations.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s : ℕ} [NeZero d]

namespace RectangleModule

variable (R : RectangleModule ι d a s) (S : RectangleModule κ d a s)

lemma common_linear_full (v : ι → ℂ) :
    ∃ w, (v,w) ∈ R.linearPencil.commonOrbit S.linearPencil R.ξ S.ξ := by
  let W := R.linearPencil.commonOrbit S.linearPencil R.ξ S.ξ
  let K := W.map (LinearMap.fst ℂ (ι → ℂ) (κ → ℂ))
  have he (u) : u ∈ K ↔ ∃ w, (u,w) ∈ W := by
    constructor
    · rintro ⟨⟨x,y⟩,hxy,h⟩
      change x = u at h
      exact ⟨y,h ▸ hxy⟩
    rintro ⟨y,h⟩
    exact ⟨(u,y),h,rfl⟩
  apply (he v).mp
  apply R.cyclic K ((he _).mpr ⟨S.ξ,Pencil.common_seed _ _ _ _⟩) _ v
  intro i j u hu
  obtain ⟨w, hw⟩ := (he u).mp hu
  exact (he _).mpr ⟨_,Pencil.common_linear (P := R.linearPencil) (Q := S.linearPencil)
    (p := (u,w)) i j hw⟩

lemma equal_isometry :
    ∃ U : Matrix κ ι ℂ, Uᴴ * U = 1 ∧ ∀ i j, U * R.centered i j = S.centered i j * U := by
  have hm := Pencil.equal_moments_of_highest (P := R.linearPencil) (Q := S.linearPencil)
    R.linear_RTT S.linear_RTT (R.highest_mixed R.toPrimitive.highest R.unit)
    (S.highest_mixed S.toPrimitive.highest S.unit)
  have hc : R.linearPencil.ClosedAdjoints S.linearPencil R.ξ S.ξ := by
    rintro ⟨m,i,j⟩ p hp
    cases m
    · change (R.Xᴴ j i *ᵥ p.1, S.Xᴴ j i *ᵥ p.2) ∈ _
      rw [R.herm, S.herm]
      exact Pencil.common_linear j i hp
    simp only [linearPencil, Pencil.entry, Matrix.zero_apply, conjTranspose_zero, zero_mulVec]
    exact Submodule.zero_mem _
  obtain ⟨U,hU,hf⟩ := Pencil.common_isometry (Pencil.common_gram hm hc) (R.common_linear_full S)
  have he := Pencil.embeds_of_common hc (R.common_linear_full S) hU hf
  refine ⟨U,hU,fun i j => ?_⟩
  have hi : U * R.X i j = S.X i j * U := he.linear i j
  rw [centered, centered, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul, hi,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end RectangleModule

namespace Ward

lemma lift_intertwines {V : Matrix κ ι ℂ}
    {A : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)} {B : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)}
    (h : ∀ i j, V * A i j = B i j * V) :
    (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * flatten A =
      flatten B * (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he := congrArg (fun M : Matrix κ ι ℂ => M i j) (h a b)
  simpa only [Matrix.mul_apply, Fintype.sum_prod_type, flatten_apply, kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, sum_ite_eq,
    sum_ite_eq', mem_univ, ite_true] using he

lemma transfer_inverse {V : Matrix κ ι ℂ} {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hv : Vᴴ * V = 1) (h : V * A = B * V) (hu : IsUnit B) : IsUnit A := by
  apply IsUnit.of_mul_eq_one (Vᴴ * Ring.inverse B * V) (mul_eq_one_comm.mp ?_)
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ,
    Ring.inverse_mul_cancel _ hu, Matrix.mul_one, hv]

lemma equal_unit (R : RectangleModule ι d a s) (S : RectangleModule κ d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) {z : ℂ} (hz : |z.re| < 1) :
    IsUnit (flatten (diagonalAction R.centered S.centered) - z • 1) := by
  obtain ⟨U,hu,he⟩ := S.equal_isometry R
  let W := (1 : Matrix ι ι ℂ) ⊗ₖ U
  have hW : Wᴴ * W = 1 := by
    rw [show W = _ from rfl, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hu, Matrix.mul_one, one_kronecker_one]
  have h (i j : Fin d) :
      W * diagonalAction R.centered S.centered i j = R.pairZ i j * W := by
    change W * (auxHom ι κ (R.centered i j) + siteHom ι κ (S.centered i j)) =
      (auxHom ι ι (R.centered i j) + siteHom ι ι (R.centered i j)) * W
    simp only [W, Matrix.mul_add, Matrix.add_mul, auxHom_apply, siteHom_apply,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, he]
  let T := W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
  have hT : Tᴴ * T = 1 := by
    unfold T
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hW,
      Matrix.mul_one, one_kronecker_one]
  apply transfer_inverse hT _ ((R.pairZ_shift_unit ha₀ ha hz).map flatten)
  rw [map_sub, map_smul, map_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, lift_intertwines h]

end Ward

end Kpz.Profile.Scatter
