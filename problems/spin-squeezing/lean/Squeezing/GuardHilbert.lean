module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! Hilbert-space estimates for the singlet-projector counterexample.
Coordinates (a,b) and (c,d) are normalized spinors. The singlet probability
of their product is ‖ad−bc‖²/2. -/
namespace Squeezing.GuardHilbert

open Complex
open scoped BigOperators InnerProductSpace

theorem singlet_product_bound (a b c d : ℂ)
    (h₁ : normSq a + normSq b = 1) (h₂ : normSq c + normSq d = 1) :
    normSq (a*d-b*c) / 2 ≤ 1/2 := by
  have h : normSq (a*d-b*c) + normSq (star a * c + star b * d) =
      (normSq a + normSq b) * (normSq c + normSq d) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [h₁,h₂] at h
  linarith [normSq_nonneg (star a*c+star b*d)]

/-- All markers pass only on the tensor product of the singlet outcomes. -/
theorem all_markers_bound {ι : Type*} (s : Finset ι) (a b c d : ι → ℂ)
    (h₁ : ∀ i ∈ s, normSq (a i) + normSq (b i) = 1)
    (h₂ : ∀ i ∈ s, normSq (c i) + normSq (d i) = 1) :
    ∏ i ∈ s, (normSq (a i*d i-b i*c i) / 2) ≤ (1/2 : ℝ)^s.card := by
  calc
    _ ≤ ∏ _i ∈ s, (1/2 : ℝ) := Finset.prod_le_prod₀
      (fun i _ => div_nonneg (normSq_nonneg _) (by norm_num))
      (fun i hi => singlet_product_bound _ _ _ _ (h₁ i hi) (h₂ i hi))
    _ = _ := by simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For a projector Hamiltonian its evolution is ψ + (z−1)Pψ.
The estimate is uniform over every phase z on the unit circle. -/
theorem phase_displacement (ψ projected : E) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(ψ + (z-1) • projected) - ψ‖ ≤ 2 * ‖projected‖ := by
  rw [add_sub_cancel_left, norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z-1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [hz]; norm_num

/-- Real expectation of a bounded operator. -/
noncomputable def expval (A : E →L[ℂ] E) (ψ : E) : ℝ :=
  (inner ℂ ψ (A ψ)).re

theorem abs_expval_le (A : E →L[ℂ] E) (ψ : E) (hψ : ‖ψ‖ = 1) :
    |expval A ψ| ≤ ‖A‖ := by
  calc
    _ ≤ ‖inner ℂ ψ (A ψ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖A ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by simpa [hψ] using! A.le_opNorm ψ

theorem expval_stability (A : E →L[ℂ] E) (ψ φ : E)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |expval A φ - expval A ψ| ≤ 2 * ‖A‖ * ‖φ-ψ‖ := by
  have hsplit : inner ℂ φ (A φ) - inner ℂ ψ (A ψ) =
      inner ℂ (φ-ψ) (A φ) + inner ℂ ψ (A (φ-ψ)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]; abel
  calc
    _ ≤ ‖inner ℂ φ (A φ) - inner ℂ ψ (A ψ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖inner ℂ (φ-ψ) (A φ)‖ + ‖inner ℂ ψ (A (φ-ψ))‖ := by
      rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖φ-ψ‖ * ‖A φ‖ + ‖ψ‖ * ‖A (φ-ψ)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖φ-ψ‖ * (‖A‖ * ‖φ‖) + ‖ψ‖ * (‖A‖ * ‖φ-ψ‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    _ = _ := by rw [hφ,hψ]; ring

/-- For a self-adjoint A on a unit vector, this is the usual variance. -/
noncomputable def variance (A : E →L[ℂ] E) (ψ : E) : ℝ :=
  expval (A.comp A) ψ - (expval A ψ)^2

theorem variance_stability (A : E →L[ℂ] E) (ψ φ : E)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |variance A φ - variance A ψ| ≤ 6 * ‖A‖^2 * ‖φ-ψ‖ := by
  let x := expval A φ
  let y := expval A ψ
  have hs : |x+y| ≤ 2*‖A‖ := (abs_add_le _ _).trans (by
    linarith [abs_expval_le A φ hφ, abs_expval_le A ψ hψ])
  have hd : |x-y| ≤ 2*‖A‖*‖φ-ψ‖ := expval_stability A ψ φ hψ hφ
  have hxy : |x^2-y^2| ≤ (2*‖A‖*‖φ-ψ‖)*(2*‖A‖) := by
    rw [sq_sub_sq, abs_mul, mul_comm |x + y|]; exact mul_le_mul hd hs (abs_nonneg _) (by positivity)
  have hsecond := expval_stability (A.comp A) ψ φ hψ hφ
  have hc := A.opNorm_comp_le A
  calc
    _ = |(expval (A.comp A) φ-expval (A.comp A) ψ) - (x^2-y^2)| := by
      congr 1; dsimp [variance,x,y]; ring
    _ ≤ |expval (A.comp A) φ-expval (A.comp A) ψ| + |x^2-y^2| := abs_sub _ _
    _ ≤ 2*‖A.comp A‖*‖φ-ψ‖ + (2*‖A‖*‖φ-ψ‖)*(2*‖A‖) :=
      add_le_add hsecond hxy
    _ ≤ 2*(‖A‖*‖A‖)*‖φ-ψ‖ + (2*‖A‖*‖φ-ψ‖)*(2*‖A‖) := by gcongr
    _ = _ := by ring

end Squeezing.GuardHilbert
