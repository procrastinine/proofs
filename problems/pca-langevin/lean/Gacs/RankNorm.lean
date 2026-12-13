import Gacs.CA

/-!
# A contraction has squared Hilbert--Schmidt norm at most its rank

We use finite complex matrices and explicitly sum squared absolute
values. In particular the rank is the ordinary linear rank. There
are no positivity restrictions on factors in a rank decomposition.
-/

noncomputable section
namespace Gacs.Correlation

open Matrix Finset
open scoped ComplexConjugate

variable {I J : Type*} [Fintype I] [Fintype J]

def sq (x : I → ℂ) := ∑ i, ‖x i‖^2

def hs (M : Matrix I J ℂ) := ∑ i, ∑ j, ‖M i j‖^2

theorem sq_star (x : I → ℂ) : star x ⬝ᵥ x = (sq x : ℂ) := by
  simp only [dotProduct,Pi.star_apply,Complex.star_def,sq,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem hs_trace (M : Matrix I J ℂ) : (Mᴴ * M).trace = (hs M : ℂ) := by
  unfold hs
  rw [sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem hs_adjoint (M : Matrix I J ℂ) : hs Mᴴ = hs M := by
  unfold hs
  rw [sum_comm]
  simp [conjTranspose_apply]

theorem hs_le_rank (M : Matrix I J ℂ) (h : ∀ x, sq (M *ᵥ x) ≤ sq x) :
    hs M ≤ M.rank := by
  classical
  let H := isHermitian_conjTranspose_mul_self M
  have ht (j : J) : H.eigenvalues j ≤ 1 := by
    let v := (H.eigenvectorBasis j).ofLp
    have hv : sq v = 1 := by
      unfold sq v
      rw [← EuclideanSpace.norm_sq_eq,OrthonormalBasis.norm_eq_one,one_pow]
    have he : (sq (M *ᵥ v) : ℂ) = (H.eigenvalues j : ℂ) := by
      rw [← sq_star,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
      rw [show (Mᴴ * M) *ᵥ v = H.eigenvalues j • v from H.mulVec_eigenvectorBasis j,
        dotProduct_smul,sq_star,hv]
      simp
    have he' := Complex.ofReal_injective he
    exact he' ▸ (h v).trans_eq hv
  have htrace : hs M = ∑ j, H.eigenvalues j := by
    apply Complex.ofReal_injective
    rw [← hs_trace, H.trace_eq_sum_eigenvalues,Complex.ofReal_sum]
    rfl
  calc
    _ ≤ ((Mᴴ * M).rank : ℝ) := by
      rw [htrace,H.rank_eq_rank_diagonal,Matrix.rank_diagonal,Fintype.card_subtype,
        ← sum_filter_ne_zero]
      refine (sum_le_sum (fun j _ => ht j)).trans_eq ?_
      simp
    _ ≤ _ := by exact_mod_cast rank_mul_le_right Mᴴ M

theorem cauchy (x y : I → ℂ) :
    ‖∑ i, x i * y i‖^2 ≤ sq x * sq y := by
  have ht := norm_sum_le (univ : Finset I) fun i => x i * y i
  simp only [norm_mul] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem bilinear (M : Matrix I J ℂ)
    (h : ∀ x y, ‖x ⬝ᵥ M *ᵥ y‖^2 ≤ sq x * sq y) : hs M ≤ M.rank := by
  apply hs_le_rank
  intro y
  have he := h (star (M *ᵥ y)) y
  rw [sq_star,Complex.norm_real,Real.norm_eq_abs, sq_abs] at he
  have hv : sq (star (M *ᵥ y)) = sq (M *ᵥ y) := by simp [sq]
  rw [hv] at he
  have hq (z : J → ℂ) : 0 ≤ sq z := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ sq (M *ᵥ y) := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [hq y]

end Gacs.Correlation
