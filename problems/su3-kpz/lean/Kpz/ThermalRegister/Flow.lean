import Kpz.ThermalRegister.Coefficients

/-!
# Weighted adjoints for correlated blocks

Forward and reverse kernels are weighted adjoints of each other,
even for a physical density which is neither real nor invariant
under reflection. The only symmetry of the density needed later,
to multiply the kernels, is spin invariance.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

variable (Sec U P)

/-- The physical matrix whose expectation measures the sector transition,
summed over an input Parseval frame. -/
def flow (i j : Fin (Sec.k+1)) :=
  ∑ p : α × α,
    let Z := liftL (Sec.P j) (vcj U (Sec.P i (unit p)))
    ptrA (Zᴴ * Z)

/-- Dimension of a register sector. -/
def dim (i : Fin (Sec.k+1)) : ℝ := Module.finrank ℂ (LinearMap.range (Sec.P i))

theorem dim_pos (i : Fin (Sec.k+1)) : 0 < dim (A := A) Sec i := by
  exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm (Sec.finrank_ne_zero i))

/-- Transition matrix between sectors after scattering off a block. -/
def kernel (i j : Fin (Sec.k+1)) : ℝ :=
  (Fintype.card α:ℝ) / dim (A := A) Sec i * (ntr (P * flow (A := A) Sec U i j)).re

theorem flow_eq (i j : Fin (Sec.k+1)) :
    flow (A := A) Sec U i j =
    (Fintype.card α : ℂ)⁻¹ • ∑ p, ∑ q,
      (amplitude (A := A) Sec U i j p q)ᴴ * amplitude (A := A) Sec U i j p q := by
  simp only [flow, element_parseval, element_projection Sec, amplitude, ← smul_sum]

variable {Sec U P}

private theorem real_square (t : ℝ) (M : Matrix ι ι ℂ) :
    ((t^2:ℝ):ℂ) • (Mᴴ*M) = ((t:ℂ) • M)ᴴ * ((t:ℂ) • M) := by
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.ofReal_pow, sq]

variable {D : Fin (Sec.k+1) → ℝ} {R : Gate α d} {n : ℕ}

theorem reversible.flow_balance [NeZero d] (h : reversible (A := A) R Sec D)
    (hs : starClosed (A := A) Sec) (i j : Fin (Sec.k+1)) :
    ((D j ^ 2:ℝ):ℂ) • flow (A := A) Sec (R.Ug (r := n)) i j =
    ((D i ^ 2:ℝ):ℂ) • flow (A := A) Sec (R.Ug (r := n))ᴴ j i := by
  rw [flow_eq, flow_eq, smul_comm, smul_comm ((D i ^ 2:ℝ):ℂ)]
  refine congrArg (fun M : Obs d n => (Fintype.card α:ℂ)⁻¹ • M) ?_
  simp only [smul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun q => ?_
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun p => ?_
  rw [real_square, real_square, h.amplitude_pair, hs.amplitude_star]
  rfl

theorem reversible.balance [NeZero d] (h : reversible (A := A) R Sec D)
    (hs : starClosed (A := A) Sec) (P : Obs d n) (i j : Fin (Sec.k+1)) :
    D j ^ 2 * dim (A := A) Sec i * kernel (A := A) Sec R.Ug P i j =
    D i ^ 2 * dim (A := A) Sec j * kernel (A := A) Sec R.Ugᴴ P j i := by
  have he := congrArg (fun M => (ntr (P*M)).re) (h.flow_balance (n := n) hs i j)
  simp only [Matrix.mul_smul, ntr_smul, Complex.re_ofReal_mul] at he
  have hi := dim_pos (A := A) Sec i
  have hj := dim_pos (A := A) Sec j
  rw [kernel, kernel]
  field_simp
  linear_combination (Fintype.card α:ℝ) * he

end Kpz.ThermalRegister
