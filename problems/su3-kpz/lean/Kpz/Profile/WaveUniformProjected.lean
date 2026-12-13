module

public import Kpz.Profile.WaveUniformSite

/-!
# Reading a quotient length from volumes

A coefficient vector with last coordinate one represents the
image of the added direction modulo the earlier plane. If its
image is orthogonal to that plane, the squared residual norm is
the ratio of the two Gram determinants. Replacing the last column
leaves the volume unchanged.
-/

@[expose] public section

noncomputable section

open Matrix Real

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n k : ℕ}

private lemma det_last_row (B : SquareMatrix (k+1))
    (hh : ∀ j : Fin k, B (Fin.last k) j.castSucc = 0) :
    B.det = B (Fin.last k) (Fin.last k) * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_row B (Fin.last k),Fin.sum_univ_castSucc]
  have he : (-1:ℂ)^((Fin.last k).val+(Fin.last k).val) = 1 := by
    rw [← two_mul,pow_mul]
    norm_num
  simp only [hh,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,he,one_mul,Fin.succAbove_last]

private lemma det_last_column (B : SquareMatrix (k+1))
    (hh : ∀ i : Fin k, B i.castSucc (Fin.last k) = 0) :
    B.det = B (Fin.last k) (Fin.last k) * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  have he : Bᵀ.submatrix Fin.castSucc Fin.castSucc =
      (B.submatrix Fin.castSucc Fin.castSucc)ᵀ := rfl
  simpa only [he,det_transpose,transpose_apply] using
    det_last_row Bᵀ (fun j => hh j)

lemma volume_replace (A : Matrix (Fin n) (Fin (k+1)) ℂ) (c : Fin (k+1) → ℂ)
    (hc : c (Fin.last k) = 1) :
    let B := A.updateCol (Fin.last k) (A *ᵥ c)
    (Bᴴ * B).det.re = (Aᴴ * A).det.re := by
  let T : SquareMatrix (k+1) := (1 : SquareMatrix (k+1)).updateCol (Fin.last k) c
  have ht : T.det = 1 := by
    have hh (j : Fin k) : T (Fin.last k) j.castSucc = 0 := by
      unfold T
      rw [updateCol_ne (Fin.castSucc_ne_last _),
        one_apply_ne (Fin.castSucc_ne_last j).symm]
    have he : T.submatrix Fin.castSucc Fin.castSucc = 1 := by
      ext i j : 1
      simp only [T,submatrix_apply,updateCol_ne (Fin.castSucc_ne_last _),Matrix.one_apply,Fin.castSucc_inj]
    rw [det_last_row T hh,he,det_one,mul_one]
    exact (Matrix.updateCol_self).trans hc
  have hd : A.updateCol (Fin.last k) (A *ᵥ c) = A*T := by
    unfold T
    rw [Matrix.mul_updateCol,Matrix.mul_one]
  dsimp only
  rw [hd,gram_mul,ht,norm_one,one_pow,mul_one]

def Residual (A : Matrix (Fin n) (Fin (k+1)) ℂ) (y : Fin n → ℂ) : Prop :=
  (∃ c : Fin (k+1) → ℂ, c (Fin.last k) = 1 ∧ A *ᵥ c = y) ∧
  ∀ j : Fin k, ∑ i, star (A i j.castSucc) * y i = 0

lemma Residual.volume {A : Matrix (Fin n) (Fin (k+1)) ℂ} {y : Fin n → ℂ}
    (h : Residual A y) :
    (Aᴴ*A).det.re = (∑ i, ‖y i‖^2) * ((lowerFrame A)ᴴ * lowerFrame A).det.re := by
  obtain ⟨⟨c,hc,hcy⟩,ho⟩ := h
  let B := A.updateCol (Fin.last k) y
  have hh : (Bᴴ*B).det.re = (Aᴴ*A).det.re := by
    simpa only [hcy] using! volume_replace A c hc
  have hg (i : Fin k) : (Bᴴ*B) i.castSucc (Fin.last k) = 0 := by
    simpa only [B,Matrix.mul_apply,conjTranspose_apply,updateCol_ne (Fin.castSucc_ne_last _),
      updateCol_self] using ho i
  have hd : (Bᴴ*B).submatrix Fin.castSucc Fin.castSucc = (lowerFrame A)ᴴ * lowerFrame A := by
    ext i j : 1
    simp only [lowerFrame,B,submatrix_apply,Matrix.mul_apply,conjTranspose_apply,
      updateCol_ne (Fin.castSucc_ne_last _),id_eq]
  have he : (Bᴴ*B) (Fin.last k) (Fin.last k) = ((∑ i, ‖y i‖^2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B,conjTranspose_apply,updateCol_self,Complex.star_def]
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← hh,det_last_column _ hg,he,hd,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Residual.quotient {G : SquareMatrix n} {V : Matrix (Fin n) (Fin (k+1)) ℂ}
    {y : Fin n → ℂ} (h : Residual (G * V) y) (hd : sqVolume G (lowerFrame V) ≠ 0) :
    RankOne.quotient G V = ∑ i, ‖y i‖^2 := by
  have he : lowerFrame (G * V) = G * lowerFrame V := by
    ext i j : 1
    rfl
  rw [RankOne.quotient,div_eq_iff hd,sqVolume,sqVolume,h.volume,he]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
