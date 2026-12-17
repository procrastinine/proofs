import Kpz.ThermalRegister.DualSectors
import Kpz.ThermalRegister.GradedWords

/-!
# Graded balance for arbitrary physical blocks

The adjoint of a register amplitude exchanges the two site indices
and replaces both register sectors by their duals. The resulting
permutation of the reverse kernel preserves row sums. At infinite
temperature even the individual entries are unchanged.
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

open DualSectors

variable [Nonempty α] {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}

local notation "σ" => perm (A:=A) Sec

theorem dual_amplitude (U : PairM α ι) (i j : Fin (Sec.k+1)) (p q : α × α) :
    (amplitude (A:=A) Sec U i j p q)ᴴ =
      amplitude (A:=A) Sec U (σ i) (σ j) p.swap q.swap := by
  rw [amplitude, amplitude, element_star, vcj_star, ← perm_star, ← perm_star,
    unit_star, unit_star]

theorem dual_tracial [Nonempty ι] (U : PairM α ι) (i j : Fin (Sec.k+1)) :
    kernel (A:=A) Sec U 1 (σ i) (σ j) = kernel (A:=A) Sec U 1 i j := by
  rw [kernel,kernel,perm_dim,Matrix.one_mul, Matrix.one_mul]
  have he : trace (flow (A:=A) Sec U i j) = trace (flow (A:=A) Sec U (σ i) (σ j)) := by
    rw [flow_eq,flow_eq,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
    refine congrArg (fun z : ℂ => (Fintype.card α:ℂ)⁻¹ * z) ?_
    simp only [Matrix.trace_sum]
    refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun p => ?_
    refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun q => ?_
    rw [Equiv.prodComm_apply,Equiv.prodComm_apply,← dual_amplitude,
      conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [ntr,ntr, he]

theorem Down.kernel (h : Down (A:=A) Sec g U) (P : Matrix ι ι ℂ) (i j : Fin (Sec.k+1))
    (hij : g i < g j) : kernel (A:=A) Sec U P i j = 0 := by
  have hzero (p q : α × α) : amplitude (A:=A) Sec U i j p q = 0 := by
    ext a b
    rw [amplitude,element_apply,pairing_proj A,h i j hij]
    simp [pairing]
  rw [Kpz.ThermalRegister.kernel,flow_eq]
  simp [hzero,ntr]

theorem Graded.amplitude_pair (h : Graded (A:=A) Sec g D U)
    (i j : Fin (Sec.k+1)) (hij : g i = g j) (p q : α × α) :
    (D j:ℂ) • amplitude (A:=A) Sec U i j p q =
      (D i:ℂ) • amplitude (A:=A) Sec Uᴴ (σ j) (σ i) q.swap p.swap := by
  rw [← dual_amplitude]
  ext a b
  have he := congrArg star (h.pair i j hij (unit p) (unit q) a b)
  simp only [star_mul', pairing_swap] at he
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at he
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, conjTranspose_apply,
    amplitude, amplitude, element_apply, element_apply, pairing_swap]
  exact he

theorem Graded.flow_balance (h : Graded (A:=A) Sec g D U)
    (i j : Fin (Sec.k+1)) (hij : g i = g j) :
    ((D j ^ 2:ℝ):ℂ) • flow (A:=A) Sec U i j =
      ((D i ^ 2:ℝ):ℂ) • flow (A:=A) Sec Uᴴ (σ j) (σ i) := by
  rw [flow_eq, flow_eq, smul_comm, smul_comm ((D i ^ 2:ℝ):ℂ)]
  refine congrArg (fun M : Matrix ι ι ℂ => (Fintype.card α:ℂ)⁻¹ • M) ?_
  simp only [smul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun q => ?_
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun p => ?_
  have sqr (t : ℝ) (M : Matrix ι ι ℂ) :
      ((t^2:ℝ):ℂ) • (Mᴴ*M) = ((t:ℂ) • M)ᴴ * ((t:ℂ) • M) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.ofReal_pow, sq]
  rw [sqr, sqr, h.amplitude_pair i j hij]
  rfl

theorem Graded.balance (h : Graded (A:=A) Sec g D U)
    (P : Matrix ι ι ℂ) (i j : Fin (Sec.k+1)) (hij : g i = g j) :
    D j ^ 2 * dim (A:=A) Sec i * kernel (A:=A) Sec U P i j =
    D i ^ 2 * dim (A:=A) Sec j * kernel (A:=A) Sec Uᴴ P (σ j) (σ i) := by
  have he := congrArg (fun M => (ntr (P*M)).re) (h.flow_balance i j hij)
  simp only [Matrix.mul_smul, ntr_smul, Complex.re_ofReal_mul] at he
  have hi := dim_pos (A:=A) Sec i
  have hj := dim_pos (A:=A) Sec j
  rw [kernel, kernel, perm_dim]
  field_simp
  linear_combination he

end Kpz.ThermalRegister
