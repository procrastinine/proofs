import Kpz.Yangian.Generator

/-!
# The large-rapidity gate expansion

Rather than multiply asymptotic expansions along a path, use the
cleared ratio equation twice. Since both labels have modulus one,
`u (r_j-r_k)` is bounded by the edge gap. Removing the linear term
in the inverse rapidity and using this estimate again bounds the
quadratic remainder, uniformly for real rapidities.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian.PairSpectrum

variable {N : ℕ} {G : LieAlg N}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Rep G ι} {B : Rep G κ} {J : Type*} [Fintype J]

namespace Labels

variable [Nonempty ι] {S : PairSpectrum A B J} {root : J} {z : ℝ → J → ℂ}
  (h : S.Labels root z)

include h

theorem label_norm (u : ℝ) (j : J) : ‖z u j‖ = 1 := by
  have hh := congrArg norm (h.unit u j)
  rw [norm_mul, norm_star, norm_one] at hh
  nlinarith [norm_nonneg (z u j)]

omit [Nonempty ι] in
theorem scaled_diff {j k : J} (he : S.graph.Adj j k) (u : ℝ) :
    (u : ℂ) * (z u j - z u k) =
      Complex.I / 2 * ((S.x j : ℂ) - S.x k) * (z u j + z u k) := by
  linear_combination h.ratios u he

theorem diff_bound {j k : J} (he : S.graph.Adj j k) (u : ℝ) :
    ‖(u : ℂ) * (z u j - z u k)‖ ≤ |S.x j - S.x k| := by
  rw [h.scaled_diff he, norm_mul, norm_mul, norm_div, Complex.norm_I,
    show ‖(2 : ℂ)‖ = 2 by norm_num, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
  rw [h.label_norm, h.label_norm]
  exact le_of_eq (by ring)

theorem first_bound (j : J) :
    ∃ C : ℝ, ∀ u : ℝ, ‖(u : ℂ) * (z u j - 1)‖ ≤ C := by
  apply along_graph (p := fun k => ∃ C : ℝ, ∀ u : ℝ, ‖(u : ℂ) * (z u k - 1)‖ ≤ C)
    S.preconnected (root := root) _ _ j
  · exact ⟨0, fun u => by simp [h.root_value]⟩
  · rintro l k he ⟨C,hC⟩
    refine ⟨|S.x l - S.x k| + C, fun u => ?_⟩
    rw [show z u l - 1 = z u l - z u k + (z u k - 1) by ring, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h.diff_bound he u) (hC u))

/-- A convenient polynomial form of the remainder on one eigenspace. -/
def remainder (S : PairSpectrum A B J) (root : J) (z : ℝ → J → ℂ)
    (u : ℝ) (j : J) : ℂ :=
  (u : ℂ)^2 * (z u j - 1) - Complex.I * u * ((S.x j : ℂ) - S.x root)

omit [Nonempty ι] in
lemma remainder_step {j k : J} (he : S.graph.Adj j k) (u : ℝ) :
    remainder S root z u j =
      Complex.I / 2 * ((S.x j : ℂ) - S.x k) *
        ((u : ℂ) * (z u j - 1) + (u : ℂ) * (z u k - 1)) + remainder S root z u k := by
  unfold remainder
  linear_combination (u : ℂ) * h.scaled_diff he u

theorem second_bound (j : J) :
    ∃ C : ℝ, ∀ u : ℝ, ‖remainder S root z u j‖ ≤ C := by
  apply along_graph (p := fun k => ∃ C : ℝ, ∀ u : ℝ, ‖remainder S root z u k‖ ≤ C)
    S.preconnected (root := root) _ _ j
  · exact ⟨0, fun u => by simp [remainder, h.root_value]⟩
  · rintro l k he ⟨C,hC⟩
    obtain ⟨L,hL⟩ := h.first_bound l
    obtain ⟨K,hK⟩ := h.first_bound k
    refine ⟨‖Complex.I / 2 * ((S.x l : ℂ) - S.x k)‖ * (L + K) + C, fun u => ?_⟩
    rw [h.remainder_step he]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (hC u)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hL u) (hK u)))
      (norm_nonneg _)

end Labels

variable (S : PairSpectrum A B J)

theorem coupling_op : S.op (fun j => (S.x j : ℂ)) = pairX A B := by
  unfold op
  simp only [← S.eig, ← Finset.mul_sum, S.complete, mul_one]

lemma op_remainder (z : ℝ → J → ℂ) (root : J) (u : ℝ) :
    S.op (Labels.remainder S root z u) =
      (u : ℂ)^2 • (S.op (z u) - 1) -
        (Complex.I * u) • (pairX A B - (S.x root : ℂ) • 1) := by
  rw [← S.coupling_op, ← S.complete]
  simp only [op, Labels.remainder, sub_smul, mul_smul, one_smul, smul_sub,
    Finset.sum_sub_distrib, smul_sum]

variable [Nonempty ι] {S} {root : J} {z : ℝ → J → ℂ}

/-- A uniform estimate, with the expansion interpreted as an operator-norm
statement on the full two-site space. -/
theorem Labels.high_rapidity (h : S.Labels root z) :
    ∃ C : ℝ, ∀ u : ℝ, u ≠ 0 →
      ‖S.op (z u) - (1 + (Complex.I/u) • (pairX A B - (S.x root : ℂ) • 1))‖ ≤ C / u^2 := by
  choose C hC using h.second_bound
  refine ⟨∑ j, C j * ‖S.P j‖, fun u hu => ?_⟩
  have hne : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have he : (u : ℂ)^2 • (S.op (z u) -
      (1 + (Complex.I/u) • (pairX A B - (S.x root : ℂ) • 1))) =
      S.op (Labels.remainder S root z u) := by
    rw [S.op_remainder, ← sub_sub, smul_sub, smul_smul,
      show (u : ℂ)^2 * (Complex.I/u) = Complex.I * u by field_simp]
  rw [le_div_iff₀ (sq_pos_of_ne_zero hu), mul_comm, ← sq_abs u,
    ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_pow, ← norm_smul, he, op]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC j u) (norm_nonneg _)

end Kpz.Yangian.PairSpectrum
