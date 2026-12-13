module

public import Mbl.Grain.Sections

/-!
# Spectral estimates on a pure point Hilbert space

An unbounded Hamiltonian can be specified by its eigenbasis and the
corresponding real energies. Matrix elements of its commutator suffice.
The energies need no growth bound and the basis can have any cardinality.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

open Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis ι ℂ E} {ω : ι → ℝ} {Y C : E →L[ℂ] E} {R : ℝ}

def HasEntries (b : HilbertBasis ι ℂ E) (ω : ι → ℝ)
    (Y C : E →L[ℂ] E) : Prop :=
  ∀ i j, ⟪b i, C (b j)⟫_ℂ = ((ω i - ω j : ℝ) : ℂ) * ⟪b i, Y (b j)⟫_ℂ

def Above (b : HilbertBasis ι ℂ E) (ω : ι → ℝ) (R : ℝ)
    (Y : E →L[ℂ] E) : Prop :=
  ∀ i j, |ω i - ω j| < R → ⟪b i, Y (b j)⟫_ℂ = 0

theorem pure_point_filter (hR : 0 < R) (hC : HasEntries b ω Y C) (hY : Above b ω R Y) :
    ‖Y‖ ≤ 33 / (2*R) * ‖C‖ := by
  classical
  refine of_section_bound b Y (by positivity) fun s => ?_
  let f : s → ℝ := fun i => ω i
  have he : realDiag f * sectionOp b s Y - sectionOp b s Y * realDiag f = sectionOp b s C := by
    ext i j
    simp only [realDiag, diagonal_mul, mul_diagonal, Matrix.sub_apply, sectionOp, Matrix.of_apply, hC i j,
      Complex.ofReal_sub, sub_mul, f, mul_comm]
  have hg : ∀ i j, sectionOp b s Y i j ≠ 0 → R ≤ |f i - f j| :=
    fun i j hn => le_of_not_gt fun hl => hn (hY i j hl)
  have hh := diagonal_filter hR hg
  rw [he] at hh
  have ha := hh.trans (mul_le_mul_of_nonneg_left (section_bound b s C)
    (by positivity : 0 ≤ 33/R))
  rw [show (33:ℝ)/(2*R) = 33/R/2 by ring]
  linarith

theorem Above.commutator (hY : Above b ω R Y) (hC : HasEntries b ω Y C) :
    Above b ω R C := by
  intro i j hl
  rw [hC, hY i j hl, mul_zero]

end Mbl.Grain
