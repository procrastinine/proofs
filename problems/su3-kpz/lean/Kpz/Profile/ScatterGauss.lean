import Kpz.Profile.ScatterCosine

/-!
# A coefficient bound from Gauss–Chebyshev quadrature

At N sample angles the nonconstant cosine waves of orders below
N are mutually orthogonal, each with squared norm N/2. This
gives a coefficient bound for complex polynomials by a finite sum.
-/

noncomputable section

open Polynomial Polynomial.Chebyshev Real Finset

namespace Kpz.Profile.Scatter.Cosine

variable {i j N : ℕ}

def angle (N k : ℕ) := (2*(k:ℝ)+1)/(2*N)*π

lemma sampled_orthogonal (hi : i < N) (hj : j < N) (hj₀ : j ≠ 0) :
    ∑ k ∈ range N, cos (i*angle N k) * cos (j*angle N k) =
      if i = j then (N:ℝ)/2 else 0 := by
  have hn : N ≠ 0 := by omega
  have hd : (T ℝ i * T ℝ j).degree < 2*N := by
    refine degree_le_natDegree.trans_lt ?_
    have he : (T ℝ i * T ℝ j).natDegree < 2*N := by
      refine natDegree_mul_le.trans_lt ?_
      simp only [natDegree_T, Int.natAbs_natCast]
      omega
    exact_mod_cast he
  have h := integral_eq_sumZeroes hn hd
  simp only [eval_mul,sumZeroes,T_real_cos,Int.cast_natCast] at h
  have hp : 0 < π / N := by positivity
  apply (mul_right_injective₀ hp.ne')
  dsimp only
  rw [show π / N * (∑ k ∈ range N, cos (i*angle N k) * cos (j*angle N k)) =
      ∫ x, (T ℝ i).eval x * (T ℝ j).eval x ∂measureT from h.symm]
  split
  · subst i
    rw [integral_T_real_mul_self_measureT_of_ne_zero hj₀]
    field_simp
  · rename_i hij
    rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij, mul_zero]

lemma sampled_wave (hi : i < N) (hj : j < N) (hj₀ : j ≠ 0) :
    ∑ k ∈ range N, wave i (angle N k) * wave j (angle N k) =
      if i = j then (N:ℂ)/2 else 0 := by
  simpa only [wave,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_zero,
    apply_ite (Complex.ofReal : ℝ → ℂ)] using congrArg Complex.ofReal (sampled_orthogonal hi hj hj₀)

lemma inversion {f : ℝ → ℂ} {c : ℕ → ℂ} (hj : j < N) (hj₀ : j ≠ 0)
    (he : ∀ x : ℝ, f (cos x) = ∑ i ∈ range N, c i * wave i x) :
    ∑ k ∈ range N, f (cos (angle N k)) * wave j (angle N k) = c j * ((N:ℂ)/2) := by
  simp_rw [he, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [sampled_wave hj hj hj₀,ite_eq_left rfl]
  intro i hi hij
  rw [sampled_wave (mem_range.mp hi) hj hj₀, ite_eq_right hij, mul_zero]

lemma coefficient {f : ℝ → ℂ} {c : ℕ → ℂ} {B : ℝ} (hj : j < N) (hj₀ : j ≠ 0)
    (he : ∀ x : ℝ, f (cos x) = ∑ i ∈ range N, c i * wave i x)
    (hb : ∀ x ∈ Set.Icc (-1:ℝ) 1, ‖f x‖ ≤ B) : ‖c j‖ ≤ 2*B := by
  have h : ‖c j * ((N:ℂ)/2)‖ ≤ N * B := by
    rw [← inversion hj hj₀ he]
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s := range N) (g := fun _ => B) fun k _ =>
        show ‖f (cos (angle N k)) * wave j (angle N k)‖ ≤ B by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (wave_norm _ _)).trans
            (hb _ (cos_mem_Icc _)))
  rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_ofNat] at h
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  apply le_of_mul_le_mul_left _ hn
  linarith

end Kpz.Profile.Scatter.Cosine
