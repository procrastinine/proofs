module

public import Kpz.Profile.WaveUniformInterlace

/-!
# A column distance from the inverse Gram matrix

Subtract the projection onto all other columns. The coefficients
of the resulting vector solve a Gram system supported at one
coordinate, which identifies its squared norm with the reciprocal
of the corresponding inverse diagonal. We also express the distance
in an orthonormal basis of the complement.
-/

@[expose] public section

noncomputable section

open Matrix Real Set
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n k l : ℕ} {A : Matrix (Fin n) (Fin k) ℂ}

lemma vector_energy (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ((∑ j, ‖v j‖^2 : ℝ) : ℂ) := by
  rw [dotProduct,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma gram_residual (hA : (Aᴴ * A).PosDef) (i : Fin k) :
    ∃ c : Fin k → ℂ, c i = 1 ∧
      ∀ j, j ≠ i → ∑ r, star (A r j) * (A *ᵥ c) r = 0 := by
  let G := Aᴴ * A
  let s := (G⁻¹ i i)⁻¹
  have hs : G⁻¹ i i ≠ 0 := (hA.inv.diag_pos (i := i)).ne'
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr
    ((posSemidef_conjTranspose_mul_self A).posDef_iff_det_ne_zero.mp hA)
  let c := G⁻¹ *ᵥ Pi.single i s
  have hc : G *ᵥ c = Pi.single i s := by
    rw [show c = G⁻¹ *ᵥ Pi.single i s from rfl,mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec]
  refine ⟨c,?_,fun j hj => ?_⟩
  · change (G⁻¹ i) ⬝ᵥ Pi.single i s = (1:ℂ)
    rw [dotProduct_single]
    exact mul_inv_cancel₀ hs
  change (Aᴴ *ᵥ A *ᵥ c) j = 0
  rw [mulVec_mulVec,show Aᴴ*A = G from rfl,hc,Pi.single_eq_of_ne hj]

theorem inverse_gram_distance (hA : (Aᴴ * A).PosDef) (i : Fin k) (c : Fin k → ℂ)
    (hi : c i = 1) (ho : ∀ j, j ≠ i → ∑ r, star (A r j) * (A *ᵥ c) r = 0) :
    (((Aᴴ * A)⁻¹ i i).re)⁻¹ = ∑ r, ‖(A *ᵥ c) r‖^2 := by
  let G := Aᴴ * A
  let b := (G *ᵥ c) i
  have he : G *ᵥ c = Pi.single i b := by
    funext j
    by_cases hj : j = i
    · rw [hj,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hj]
    change ((Aᴴ * A) *ᵥ c) j = 0
    rw [← mulVec_mulVec]
    exact ho j hj
  have hb : ((∑ r, ‖(A *ᵥ c) r‖^2 : ℝ) : ℂ) = b := by
    rw [← vector_energy,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,show Aᴴ*A = G from rfl,
      he,dotProduct_single,Pi.star_apply,hi,star_one,one_mul]
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr
    ((posSemidef_conjTranspose_mul_self A).posDef_iff_det_ne_zero.mp hA)
  have hc : (G⁻¹ *ᵥ G *ᵥ c) i = 1 := by
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec,hi]
  rw [he] at hc
  change (G⁻¹ i) ⬝ᵥ Pi.single i b = 1 at hc
  rw [dotProduct_single,← hb] at hc
  have hl := congrArg Complex.re hc
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.one_re] at hl
  exact inv_eq_of_mul_eq_one_right hl

lemma complementary_columns {U : Matrix (Fin n) (Fin l) ℂ} (hA : (Aᴴ * A).PosDef)
    (hU : Uᴴ * U = 1) (ho : Uᴴ * A = 0) (hl : k+l=n) :
    colSpace A + U * Uᴴ = 1 := by
  obtain ⟨ha,hb,ht⟩ := colSpace_orthogonal hA
  have he : U * Uᴴ * colSpace A = 0 := by
    rw [colSpace,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc U Uᴴ A,ho,
      Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
  have he' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,ha,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_zero] at he'
  let P := colSpace A + U*Uᴴ
  have hp : Pᴴ = P := by
    unfold P
    rw [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,ha]
  have hq : P*P = P := by
    unfold P
    rw [add_mul,mul_add,mul_add,he,he',hb,zero_add,add_zero,
      ← Matrix.mul_assoc (U * Uᴴ) U Uᴴ,Matrix.mul_assoc U Uᴴ U,hU,Matrix.mul_one]
  have hu : trace P = n := by
    unfold P
    rw [trace_add,ht,trace_mul_comm U,hU,trace_one,Fintype.card_fin,← Nat.cast_add,hl]
  have hz : 1-P = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff]
    rw [conjTranspose_sub,conjTranspose_one,hp,sub_mul,one_mul,mul_sub,mul_one,hq,sub_self,
      sub_zero,trace_sub,hu,trace_one,Fintype.card_fin,sub_self]
  exact (sub_eq_zero.mp hz).symm

theorem inverse_gram_projection (hA : (Aᴴ * A).PosDef) (i : Fin k)
    (U : Matrix (Fin n) (Fin l) ℂ) (hU : Uᴴ * U = 1)
    (ho : ∀ j, j ≠ i → ∀ r, (Uᴴ * A) r j = 0) (hl : k+l=n+1) :
    (((Aᴴ * A)⁻¹ i i).re)⁻¹ = ∑ r, ‖(Uᴴ * A) r i‖^2 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let B := A.submatrix id i.succAbove
    have hb : (Bᴴ * B).PosDef := by
      unfold B
      rw [conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
      exact hA.submatrix Fin.succAbove_right_injective
    have hu : Uᴴ * B = 0 := by
      ext r j : 1
      exact ho (i.succAbove j) (Fin.succAbove_ne _ _) r
    have hh := complementary_columns hb hU hu (by omega)
    obtain ⟨c,hi,hc⟩ := gram_residual hA i
    let y := A *ᵥ c
    have hy : Bᴴ *ᵥ y = 0 := by
      funext j
      exact hc (i.succAbove j) (Fin.succAbove_ne _ _)
    have hz : (U * Uᴴ) *ᵥ y = y := by
      have hx := congrArg (fun C : SquareMatrix n => C *ᵥ y) hh
      simp only [add_mulVec,one_mulVec,colSpace,← mulVec_mulVec,hy,mulVec_zero,zero_add] at hx
      rwa [← mulVec_mulVec]
    have hq : Uᴴ *ᵥ y = (Uᴴ * A).col i := by
      unfold y
      rw [mulVec_mulVec]
      funext r
      rw [mulVec,dotProduct,Finset.sum_eq_single i]
      · rw [hi,mul_one,col_apply]
      · intro j _ hji
        rw [ho j hji,zero_mul]
      simp
    have he : star y ⬝ᵥ y = star (Uᴴ *ᵥ y) ⬝ᵥ Uᴴ *ᵥ y := by
      rw [star_mulVec Uᴴ y,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,hz]
    rw [vector_energy,vector_energy,hq] at he
    exact (inverse_gram_distance hA i c hi hc).trans (Complex.ofReal_injective he)

theorem inverse_gram_ambient {d : ℕ} (W : Matrix (Fin d) (Fin n) ℂ)
    (V : Matrix (Fin d) (Fin k) ℂ) (hA : ((Wᴴ * V)ᴴ * (Wᴴ * V)).PosDef) (i : Fin k)
    (U : Matrix (Fin n) (Fin l) ℂ) (hU : Uᴴ * U = 1)
    (ho : ∀ j, j ≠ i → ∀ r, ((W*U)ᴴ * V) r j = 0) (hl : k+l=n+1) :
    ((((Wᴴ * V)ᴴ * (Wᴴ * V))⁻¹ i i).re)⁻¹ = ∑ r, ‖((W*U)ᴴ *ᵥ V.col i) r‖^2 := by
  rw [conjTranspose_mul,Matrix.mul_assoc] at ho
  have hh : ((W*U)ᴴ *ᵥ V.col i) = (Uᴴ * (Wᴴ * V)).col i := by
    rw [conjTranspose_mul,← Matrix.mul_assoc]
    rfl
  rw [hh]
  exact inverse_gram_projection hA i U hU ho hl

end Kpz.Profile.UniformColour.Certificate.Angular
