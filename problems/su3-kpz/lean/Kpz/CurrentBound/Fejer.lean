import Kpz.Defs

/-!
# lem:fejer

For a contraction `T` on a Hilbert space, a vector `y` and `N ≥ 1`,
`‖N⁻¹ Σ_{n<N} T^n y‖² ≤ N⁻¹‖y‖² + 2N⁻¹ Σ_{n=1}^{N-1} |⟨y, T^n y⟩|`.

The manuscript proves this with an isometric dilation. Here: with `S_M = Σ_{n<M} T^n y`,
`S_{M+1} = y + T S_M`, so `‖S_{M+1}‖² ≤ ‖y‖² + 2|⟨y, T S_M⟩| + ‖S_M‖²` (contraction), and
induction gives `‖S_M‖² ≤ M‖y‖² + 2M Σ_{m=1}^{M-1} |⟨y,T^m y⟩|`.
-/

noncomputable section

open scoped InnerProductSpace

namespace Kpz.CurrentBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Partial sums `S_M = Σ_{n<M} T^n y`. -/
private def psum (T : H →L[ℂ] H) (y : H) (M : ℕ) : H := ∑ n ∈ Finset.range M, (T ^ n) y

private lemma psum_succ (T : H →L[ℂ] H) (y : H) (M : ℕ) :
    psum T y (M + 1) = y + T (psum T y M) := by
  unfold psum
  rw [Finset.sum_range_succ', map_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [pow_succ', ContinuousLinearMap.mul_apply]

private lemma inner_psum (T : H →L[ℂ] H) (y : H) (M : ℕ) :
    ‖⟪y, T (psum T y M)⟫_ℂ‖ ≤ ∑ m ∈ Finset.Ico 1 (M + 1), ‖⟪y, (T ^ m) y⟫_ℂ‖ := by
  unfold psum
  rw [map_sum, inner_sum]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro n _
  rw [add_comm 1 n, pow_succ', ContinuousLinearMap.mul_apply]

private lemma psum_bound (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (y : H) (M : ℕ) :
    ‖psum T y M‖ ^ 2 ≤ M * ‖y‖ ^ 2 + 2 * M * ∑ m ∈ Finset.Ico 1 M, ‖⟪y, (T ^ m) y⟫_ℂ‖ := by
  induction M with
  | zero => simp [psum]
  | succ M ih =>
    set A := fun M => ∑ m ∈ Finset.Ico 1 M, ‖⟪y, (T ^ m) y⟫_ℂ‖ with hA
    have hmono : A M ≤ A (M + 1) := by
      simp only [hA]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ico_subset_Ico le_rfl (Nat.le_succ M)
      · intros; exact norm_nonneg _
    have hAnn : 0 ≤ A M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hTz : ‖T (psum T y M)‖ ≤ ‖psum T y M‖ := by
      simpa using T.le_of_opNorm_le hT (psum T y M)
    have hre : RCLike.re ⟪y, T (psum T y M)⟫_ℂ ≤ A (M + 1) :=
      (RCLike.re_le_norm _).trans (inner_psum T y M)
    rw [psum_succ, @norm_add_sq ℂ]
    have h1 : ‖T (psum T y M)‖ ^ 2 ≤ ‖psum T y M‖ ^ 2 := by
      gcongr
    have : (M : ℝ) * A M ≤ M * A (M + 1) := by gcongr
    push_cast
    change ‖y‖ ^ 2 + 2 * RCLike.re ⟪y, T (psum T y M)⟫_ℂ + ‖T (psum T y M)‖ ^ 2
      ≤ (M + 1) * ‖y‖ ^ 2 + 2 * (M + 1) * A (M + 1)
    change ‖psum T y M‖ ^ 2 ≤ M * ‖y‖ ^ 2 + 2 * M * A M at ih
    nlinarith

/-- **lem:fejer**. -/
theorem fejer_bound (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (y : H) (N : ℕ) (hN : 1 ≤ N) :
    ‖fejer T N y‖ ^ 2 ≤ (N : ℝ)⁻¹ * ‖y‖ ^ 2
      + 2 * (N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico 1 N, ‖⟪y, (T ^ n) y⟫_ℂ‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfe : fejer T N y = ((N : ℂ)⁻¹) • psum T y N := by
    simp [fejer, psum]
  rw [hfe, norm_smul, mul_pow, norm_inv, Complex.norm_natCast]
  have hb := psum_bound T hT y N
  have hinv : ((N : ℝ)⁻¹) ^ 2 = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := by ring
  rw [hinv]
  calc (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ‖psum T y N‖ ^ 2
      ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N * ‖y‖ ^ 2
          + 2 * N * ∑ m ∈ Finset.Ico 1 N, ‖⟪y, (T ^ m) y⟫_ℂ‖) := by gcongr
    _ = _ := by field_simp <;> ring

end Kpz.CurrentBound
