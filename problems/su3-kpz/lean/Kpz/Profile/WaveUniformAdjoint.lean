module

public import Kpz.Profile.WaveUniformEigen
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Linear maps that commute with unitary conjugation

For a fixed traceless probe to determine a whole matrix variance, it
suffices to classify the maps that commute with a change of orthonormal
basis. Sign flips and permutations determine the map on diagonal matrix
units. Diagonalization and complex linearity then determine it everywhere.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {F : SquareMatrix n →ₗ[ℂ] SquareMatrix n}

def AdjointInvariant (F : SquareMatrix n →ₗ[ℂ] SquareMatrix n) : Prop :=
  ∀ U : SquareMatrix n, Uᴴ * U = 1 → ∀ X, F (U * X * Uᴴ) = U * F X * Uᴴ

namespace AdjointInvariant

private lemma permute (h : AdjointInvariant F) (σ : Equiv.Perm (Fin n)) (X : SquareMatrix n) :
    F (X.submatrix σ σ) = (F X).submatrix σ σ := by
  have hu : (σ.permMatrix ℂ)ᴴ * σ.permMatrix ℂ = 1 := by
    rw [conjTranspose_permMatrix,← permMatrix_mul,mul_inv_cancel,permMatrix_one]
  have he (Y : SquareMatrix n) :
      σ.permMatrix ℂ * Y * (σ.permMatrix ℂ)ᴴ = Y.submatrix σ σ := by
    rw [conjTranspose_permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    rfl
  simpa only [he] using h _ hu X

private lemma off (h : AdjointInvariant F) (a i j : Fin n) (hij : i ≠ j) :
    F (single a a 1) i j = 0 := by
  let d (k : Fin n) : ℂ := if k = i then -1 else 1
  have hs : (diagonal d)ᴴ = diagonal d := by
    ext k l
    by_cases hkl : k = l
    · subst l
      by_cases hk : k = i <;> simp [d,hk]
    simp [diagonal_apply_ne _ hkl,diagonal_apply_ne _ (Ne.symm hkl)]
  have hu : (diagonal d)ᴴ * diagonal d = 1 := by
    rw [hs,diagonal_mul_diagonal]
    ext k l
    by_cases hkl : k = l
    · subst l
      by_cases hk : k = i <;> simp [d,hk]
    simp [diagonal_apply_ne _ hkl,one_apply_ne hkl]
  have he : diagonal d * single a a 1 * (diagonal d)ᴴ = single a a 1 := by
    rw [hs]
    ext k l
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hk : a = k ∧ a = l
    · obtain ⟨rfl,rfl⟩ := hk
      by_cases ha : a = i <;> simp [d,ha]
    simp [hk]
  have hx := h _ hu (single a a 1)
  rw [he,hs] at hx
  have hy := congrArg (fun M : SquareMatrix n => M i j) hx
  simp only [mul_diagonal,diagonal_mul,d,ite_true,hij.symm,ite_false,neg_one_mul,mul_one] at hy
  linear_combination (norm := ring) hy / 2

private lemma other (h : AdjointInvariant F) (a i j : Fin n) (hi : a ≠ i) (hj : a ≠ j) :
    F (single a a 1) i i = F (single a a 1) j j := by
  let σ := Equiv.swap i j
  have ha : σ a = a := Equiv.swap_apply_of_ne_of_ne hi hj
  have he : (single a a (1:ℂ)).submatrix σ σ = single a a 1 := by
    ext k l
    simp only [submatrix_apply,single_apply]
    simp only [show (a = σ k) = (a = k) by rw [← ha,σ.injective.eq_iff,ha],
      show (a = σ l) = (a = l) by rw [← ha,σ.injective.eq_iff,ha]]
  have ht := h.permute σ (single a a 1)
  rw [he] at ht
  simpa [σ] using congrArg (fun M : SquareMatrix n => M i i) ht

private lemma units (h : AdjointInvariant F) (hn : 1 < n) :
    ∃ c b : ℂ, ∀ i : Fin n, F (single i i 1) = c • single i i 1 + b • 1 := by
  let a : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have hj : a ≠ j := by simp [a,j]
  let b := F (single a a 1) j j
  let c := F (single a a 1) a a - b
  have ha : F (single a a 1) = c • single a a 1 + b • 1 := by
    ext k l
    by_cases hkl : k = l
    · subst l
      by_cases hk : a = k
      · subst k
        simp [c]
      simp [hk,b,h.other a k j hk hj]
    simp [h.off a k l hkl,hkl,show ¬(a = k ∧ a = l) by grind]
  refine ⟨c,b,fun i => ?_⟩
  let σ := Equiv.swap i a
  have hi : σ i = a := Equiv.swap_apply_left _ _
  have he : (single a a (1:ℂ)).submatrix σ σ = single i i 1 := by
    ext k l
    simp only [submatrix_apply,single_apply,← hi,σ.injective.eq_iff]
  have ht := h.permute σ (single a a 1)
  rw [he,ha] at ht
  rw [ht]
  ext k l
  simp only [submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,σ.injective.eq_iff,
    single_apply,← hi]

private lemma on_diagonal (h : AdjointInvariant F) (hn : 1 < n) :
    ∃ c b : ℂ, ∀ d : Fin n → ℂ,
      F (diagonal d) = c • diagonal d + (b*trace (diagonal d)) • 1 := by
  obtain ⟨c,b,hc⟩ := h.units hn
  refine ⟨c,b,fun d => ?_⟩
  have hd (i : Fin n) :
      F (single i i (d i)) = c • single i i (d i) + (b*d i) • 1 := by
    have hi : single i i (d i) = d i • single i i (1:ℂ) := by simp [smul_single]
    rw [hi,map_smul,hc,smul_add,smul_comm (d i) c,mul_comm b,mul_smul]
  rw [trace_diagonal,← sum_single_eq_diagonal,map_sum]
  simp only [hd,Finset.sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul,← Finset.mul_sum]

private lemma on_hermitian (h : AdjointInvariant F) (hn : 1 < n) :
    ∃ c b : ℂ, ∀ X : SquareMatrix n, X.IsHermitian →
      F X = c • X + (b*trace X) • 1 := by
  obtain ⟨c,b,hc⟩ := h.on_diagonal hn
  refine ⟨c,b,fun X hx => ?_⟩
  obtain ⟨_,U,hu,hd⟩ := eigen_basis hx
  have hv := mul_eq_one_comm.mp hu
  let d (i : Fin n) := (eigen X i.val : ℂ)
  have he : U * diagonal d * Uᴴ = X := by
    change U * diagonal (fun i : Fin n => (eigen X i.val : ℂ)) * Uᴴ = X
    rw [← hd,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
      Matrix.mul_assoc,hv,Matrix.mul_one]
  have ht : trace (diagonal d) = trace X := by
    rw [← he,trace_mul_cycle,hu,Matrix.one_mul]
  have hf := h _ hu (diagonal d)
  rw [hc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hv,he,ht] at hf
  exact hf

theorem classify (h : AdjointInvariant F) (hn : 1 < n) :
    ∃ c b : ℂ, ∀ X : SquareMatrix n, F X = c • X + (b*trace X) • 1 := by
  obtain ⟨c,b,hc⟩ := h.on_hermitian hn
  refine ⟨c,b,fun X => ?_⟩
  have ha : (X + Xᴴ).IsHermitian := by simp [IsHermitian,add_comm]
  have hs : (Complex.I • (X - Xᴴ)).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have he := hc _ ha
  have hf := hc _ hs
  rw [map_smul,map_sub,trace_smul,trace_sub] at hf
  rw [map_add,trace_add] at he
  have hg := congrArg (fun A : SquareMatrix n => -Complex.I • A) hf
  simp only [smul_eq_mul,smul_add,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at hg
  have hcancel (x : ℂ) : -(Complex.I * (x * Complex.I)) = x := by
    rw [mul_left_comm,Complex.I_mul_I]
    ring
  rw [hcancel,← mul_assoc b Complex.I,← mul_assoc,← neg_mul,hcancel] at hg
  linear_combination (norm := module) (1/2:ℂ) • he + (1/2:ℂ) • hg

theorem traceless (h : AdjointInvariant F) (hn : 1 < n) (ht : F 1 = 0) :
    ∃ c : ℂ, (∀ X : SquareMatrix n, trace X = 0 → F X = c • X) ∧
      ∑ i, ∑ j, F (single i j 1) i j = c * ((n:ℂ)^2 - 1) := by
  obtain ⟨c,b,hc⟩ := h.classify hn
  have he : c + b*n = 0 := by
    have hi : Fin n := ⟨0,by omega⟩
    rw [hc,trace_one,Fintype.card_fin] at ht
    simpa using congrArg (fun A : SquareMatrix n => A hi hi) ht
  refine ⟨c,fun X hx => by simp [hc,hx],?_⟩
  have hs (i j : Fin n) : F (single i j 1) i j = c + if i = j then b else 0 := by
    by_cases hij : i = j
    · subst j
      simp [hc]
    simp [hc,hij]
  simp only [hs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  linear_combination he

end AdjointInvariant

end Kpz.Profile.UniformColour.Certificate.Angular
