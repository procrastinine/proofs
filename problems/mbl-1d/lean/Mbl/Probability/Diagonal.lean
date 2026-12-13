module

public import Mbl.Probability.Spacing
public import Mbl.Memory.Bounds

/-!
# Diagonal perturbations of a many-body Hamiltonian

All that is needed of a collection of real diagonal functions is a bounded
expansion of the coordinate projections, up to constants. A rectangular
orthogonal system with the constant row omitted is one way to arrange this.
The deterministic part of the matrix can be any Hermitian interaction.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {ι I : Type*} [DecidableEq ι]

export Mbl.Memory (realDiag realDiag_hermitian)

variable [Fintype ι] [Fintype I]

/-- An expansion of each indicator of a configuration in the available
diagonal functions and a scalar. -/
def DiagonalSpan (d : I → ι → ℝ) (K : ℝ) : Prop :=
  ∀ b, ∃ (r : ℝ) (c : I → ℝ), (∑ i, |c i|) ≤ K ∧
    ∀ a, r + ∑ i, c i * d i a = if a = b then 1 else 0

omit [DecidableEq ι] in
lemma unit_sum_sq {x : ι → ℂ} (hx : star x ⬝ᵥ x = 1) :
    ∑ a, ‖x a‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one]
  simpa only [dotProduct, Pi.star_apply, Complex.star_def] using hx

/-- Expansion of a diagonal matrix element in the disorder directions. -/
lemma diagonal_expansion (d : I → ι → ℝ) (r : ℝ) (c : I → ℝ) (x y : ι → ℂ) :
    (r : ℂ) * (star x ⬝ᵥ y) + ∑ i, (c i : ℂ) * elem x (realDiag (d i)) y =
      ∑ a, ((r + ∑ i, c i * d i a : ℝ) : ℂ) * (star (x a) * y a) := by
  simp only [dotProduct, elem, realDiag, mulVec_diagonal, Pi.star_apply, mul_sum]
  rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_add, Complex.ofReal_sum, add_mul, sum_mul]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [Complex.ofReal_mul]
  ring

theorem DiagonalSpan.resolves {d : I → ι → ℝ} {K : ℝ} (h : DiagonalSpan d K) :
    Resolves (fun i => realDiag (d i)) (fun b x => x b) K := by
  refine ⟨fun _ => unit_sum_sq, ?_⟩
  intro b
  obtain ⟨r, c, hcost, hexp⟩ := h b
  refine ⟨r, fun i => (c i : ℂ), ?_, ?_⟩
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hcost
  intro x y
  rw [RCLike.inner_apply, mul_comm, ← Complex.star_def, diagonal_expansion]
  simp [hexp, apply_ite]

omit [Fintype ι] in
/-- A scaled orthogonal table gives the desired projections by summing
its products. There is no restriction on the relative sizes of the
nonzero amplitudes. -/
theorem diagonalSpan_of_orthogonal {χ : I → ι → ℝ} {a : I → ℝ} {C K : ℝ}
    (hC : 0 < C) (ha : ∀ i, a i ≠ 0)
    (ho : ∀ x y, 1 + ∑ i, χ i x * χ i y = if x = y then C else 0)
    (hk : ∀ b, ∑ i, |χ i b| / |a i| ≤ C * K) :
    DiagonalSpan (fun i x => a i * χ i x) K := by
  intro b
  refine ⟨1 / C, fun i => (χ i b / a i) / C, ?_, ?_⟩
  · simp only [abs_div, abs_of_pos hC, ← sum_div]
    rw [div_le_iff₀ hC, mul_comm K]
    exact hk b
  intro x
  have hsum :
      (∑ i, χ i b / a i / C * (a i * χ i x)) = (∑ i, χ i x * χ i b) / C := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    field_simp [ha i]
  rw [hsum, ← add_div, ho]
  split <;> simp [hC.ne']

variable [DecidableEq I] [Nonempty ι] {μ : Measure (I → ℝ)}
  [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

/-- Limited attraction for diagonal random couplings in an arbitrary
background, uniform in all its entries. -/
theorem DiagonalSpan.smallGap_measure {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {d : I → ι → ℝ} {K : ℝ} (hK : 0 < K) (h : DiagonalSpan d K)
    (hμ : ∀ i, ConditionalBound μ i q) {δ : ℝ} (hδ : 0 < δ) :
    μ {x | SmallGap (hamiltonian A (fun i => realDiag (d i)) x) δ} ≤
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (16 * Fintype.card ι * K * δ)) :=
  affine_smallGap_measure hA (fun _ => realDiag_hermitian _) hK h.resolves hμ hδ

end Mbl.Probability
