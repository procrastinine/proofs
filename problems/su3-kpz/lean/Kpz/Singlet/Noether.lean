import Kpz.Singlet.Defs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic

/-! Noether charges of the singlet-projector chains (def:singlet).

`Kpz.Singlet.SingletBondDiffusive` is stated for Hermitian one-site matrices `X` with
`Xᵀ J = - J X`. This file shows that every Noether charge of def:singlet has this property: if
`g(s)` is a curve of unitary matrices through the identity which preserve the bilinear form
`(x, y) ↦ xᵀ J y`, that is `g(s)ᵀ J g(s) = J` (for instance `g(s) = ρ(exp(s Y₀))` for a unitary
representation `ρ` of a Lie group preserving the form), and `Y = g'(0)` (entrywise), then
`X = -i Y` is Hermitian and `Xᵀ J = - J X` (the first step of the proof of
lem:alternating). This covers the three cases (A) `SU(2)` with spin `S ≥ 1`, (B) `SO(d)` and
(C) `Sp(d)` of def:singlet. In case (B), `J = 1` and the condition says that `X = i A` for a real
antisymmetric matrix `A`. -/

noncomputable section
open Matrix

namespace Kpz.Singlet

variable {d : ℕ}

/-- The derivative at the identity of a curve of matrices preserving the bilinear form of `J`
satisfies `Yᵀ J + J Y = 0`. -/
theorem transpose_mul_add_of_curve {J Y : Matrix (Fin d) (Fin d) ℂ}
    {g : ℝ → Matrix (Fin d) (Fin d) ℂ} (h0 : g 0 = 1)
    (e : ∀ k i, HasDerivAt (fun s => g s k i) (Y k i) 0)
    (hJ : ∀ s, (g s)ᵀ * J * g s = J) : Yᵀ * J + J * Y = 0 := by
  ext i j
  have h1 : HasDerivAt (fun s => ∑ l, (∑ k, g s k i * J k l) * g s l j)
      (∑ l, ((∑ k, Y k i * J k l) * g 0 l j + (∑ k, g 0 k i * J k l) * Y l j)) 0 :=
    HasDerivAt.fun_sum fun l _ =>
      (HasDerivAt.fun_sum fun k _ => (e k i).mul_const (J k l)).mul (e l j)
  have h2 : (fun s => ∑ l, (∑ k, g s k i * J k l) * g s l j) = fun _ => J i j := by
    funext s
    have h := congrFun (congrFun (hJ s) i) j
    simpa [Matrix.mul_apply] using h
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (J i j))
  rw [h0] at h3
  simpa [Matrix.mul_apply, Matrix.one_apply, Finset.sum_add_distrib] using h3

/-- The derivative at the identity of a curve of unitary matrices is anti-Hermitian. -/
theorem conjTranspose_eq_neg_of_curve {Y : Matrix (Fin d) (Fin d) ℂ}
    {g : ℝ → Matrix (Fin d) (Fin d) ℂ} (h0 : g 0 = 1)
    (e : ∀ k i, HasDerivAt (fun s => g s k i) (Y k i) 0)
    (hU : ∀ s, (g s)ᴴ * g s = 1) : Yᴴ = -Y := by
  rw [eq_neg_iff_add_eq_zero]
  ext i j
  have h1 : HasDerivAt (fun s => ∑ k, star (g s k i) * g s k j)
      (∑ k, (star (Y k i) * g 0 k j + star (g 0 k i) * Y k j)) 0 :=
    HasDerivAt.fun_sum fun k _ => (e k i).star.mul (e k j)
  have h2 : (fun s => ∑ k, star (g s k i) * g s k j) =
      fun _ => (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    funext s
    have h := congrFun (congrFun (hU s) i) j
    simpa [Matrix.mul_apply] using h
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin d) (Fin d) ℂ) i j))
  rw [h0] at h3
  simpa [Matrix.one_apply, Finset.sum_add_distrib] using h3

/-- An anti-Hermitian element `Y` of the Lie algebra of the group preserving the bilinear form
of `J` gives the charge `X = -i Y`, which is Hermitian with `Xᵀ J = - J X`. -/
theorem noether_of_lie {J Y : Matrix (Fin d) (Fin d) ℂ} (hY : Yᴴ = -Y)
    (hYJ : Yᵀ * J + J * Y = 0) :
    ((-Complex.I) • Y)ᴴ = (-Complex.I) • Y ∧
      ((-Complex.I) • Y)ᵀ * J = -(J * ((-Complex.I) • Y)) := by
  constructor
  · rw [conjTranspose_smul, hY]
    simp
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, eq_neg_of_add_eq_zero_left hYJ]
    simp

/-- Every Noether charge of def:singlet satisfies the hypotheses of
`Kpz.Singlet.SingletBondDiffusive`: the generator `X = -i g'(0)` of a curve of unitary matrices
preserving the bilinear form of `J` is Hermitian and `Xᵀ J = - J X`. -/
theorem noether_of_curve {J Y : Matrix (Fin d) (Fin d) ℂ} {g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (h0 : g 0 = 1) (hg : ∀ k i, HasDerivAt (fun s => g s k i) (Y k i) 0)
    (hU : ∀ s, (g s)ᴴ * g s = 1)
    (hJ : ∀ s, (g s)ᵀ * J * g s = J) :
    ((-Complex.I) • Y)ᴴ = (-Complex.I) • Y ∧
      ((-Complex.I) • Y)ᵀ * J = -(J * ((-Complex.I) • Y)) :=
  noether_of_lie (conjTranspose_eq_neg_of_curve h0 hg hU) (transpose_mul_add_of_curve h0 hg hJ)

/-- Case (B) of def:singlet, `G = SO(d)` with `J = 1`: the Noether charges are the matrices
`X = -i A` with `A` real antisymmetric. -/
theorem noether_orthogonal (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = -A) :
    ((-Complex.I) • A.map Complex.ofReal)ᴴ = (-Complex.I) • A.map Complex.ofReal ∧
      ((-Complex.I) • A.map Complex.ofReal)ᵀ * (1 : Matrix (Fin d) (Fin d) ℂ) =
        -(1 * ((-Complex.I) • A.map Complex.ofReal)) := by
  have hT : (A.map Complex.ofReal)ᵀ = -A.map Complex.ofReal := by
    rw [← transpose_map, hA]
    ext i j
    simp
  have hH : (A.map Complex.ofReal)ᴴ = -A.map Complex.ofReal := by
    rw [← hT]
    ext i j
    simp
  refine noether_of_lie hH ?_
  rw [hT, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]

end Kpz.Singlet
