import Kpz.Profile.WaveUniformEigen
import Kpz.Profile.WaveUniformTransfer

/-!
# Logarithmic size of a complex diagonal

The unordered sum of squared logarithms can be evaluated before
sorting the singular values. A diagonal unitary removes the
phases and the remaining matrix is an exponential of a real
diagonal.
-/

noncomputable section

open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ}

private lemma unitary_right {A U : SquareMatrix n} (ha : A.det ≠ 0) (hu : Uᴴ*U=1) :
    stretchSq (A*U) = stretchSq A := by
  have h := canonical ha
  have ht : Singular (A*U) (logarithms A) := by
    obtain ⟨Y,Z,hy,hz,he⟩ := h.factors
    exact ⟨h.sorted,Y,Z*U,hy,
      by rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Zᴴ,hz,Matrix.one_mul,hu],
      by conv_lhs => rw [he,Matrix.mul_assoc]⟩
  exact Finset.sum_congr rfl fun _ hi => congrArg (· ^ 2) (ht.logarithms_eq (Finset.mem_range.mp hi))

theorem diagonal_square (a : Fin n → ℂ) (ha : ∀ i, a i ≠ 0) :
    stretchSq (Matrix.diagonal a) = ∑ i, (log ‖a i‖)^2 := by
  let u (i : Fin n) : ℂ := a i / ‖a i‖
  let H : SquareMatrix n := Matrix.diagonal (fun i => (log ‖a i‖ : ℂ))
  have hn (i) : 0 < ‖a i‖ := norm_pos_iff.mpr (ha i)
  have hu : (Matrix.diagonal u)ᴴ * Matrix.diagonal u = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    have hw : ‖u i‖ = 1 := by
      unfold u
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hn i).le,div_self (hn i).ne']
    change conj (u i) * u i = 1
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one]
  have hh : H.IsHermitian := by
    change Hᴴ = H
    simp [H,diagonal_conjTranspose]
  have hp : NormedSpace.exp H = Matrix.diagonal (fun i => (‖a i‖:ℂ)) := by
    unfold H
    rw [Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp,Real.exp_log (hn i)]
  have hd : (NormedSpace.exp H).det ≠ 0 := by
    rw [hp,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hn i).ne'
  have he : Matrix.diagonal a = NormedSpace.exp H * Matrix.diagonal u := by
    rw [hp,diagonal_mul_diagonal]
    congr 1
    funext i
    unfold u
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hn i).ne')]
  rw [he,unitary_right hd hu]
  change (∑ i ∈ Finset.range n, (eigen H i)^2) = _
  rw [← eigen_square hh]
  unfold H
  rw [diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [pow_two]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
