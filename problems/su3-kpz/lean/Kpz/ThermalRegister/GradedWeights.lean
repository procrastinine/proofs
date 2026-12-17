import Kpz.ThermalRegister.GradedFlow
import Kpz.ThermalRegister.Weights

/-!
# A weighted norm for the graded sweep

The same dimension and residue weights apply to every physical
density. On a grade they give the exact column test after a
permutation by duality, even if the density is not real.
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

variable {B : ℝ} {r : ℕ}

/-- Uniform data of the leading coefficients. -/
structure GradeBounds (Sec : LaxData.Sectors A.T)
    (g : Fin (Sec.k+1) → ℕ) (D : Fin (Sec.k+1) → ℝ) (B : ℝ) (r : ℕ) : Prop where
  depth : ∀ i, g i ≤ r
  lower : ∀ i, 1 ≤ |D i|
  upper : ∀ i, |D i| ≤ B

namespace GradeBounds

variable (C : GradeBounds (A:=A) Sec g D B r)

include C in
theorem size : 1 ≤ B := (C.lower 0).trans (C.upper 0)

def grading (C : GradeBounds (A:=A) Sec g D B r) :
    Grading (Fin (Sec.k+1)) ((B * Fintype.card α)^2) r where
  g := g
  w i := (B / |D i|)^2 * dim (A:=A) Sec i
  depth := C.depth
  lower i := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ((one_le_div (zero_lt_one.trans_le (C.lower i))).mpr (C.upper i)))
    (dim_lower Sec i)
  mass := by
    rw [mul_pow, ← dim_sum (A:=A) Sec, Finset.mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (dim_pos Sec i).le
    have hb := zero_le_one.trans C.size
    exact pow_le_pow_left₀ (div_nonneg hb (abs_nonneg _)) (div_le_self hb (C.lower i)) _
  size := one_le_pow₀ (one_le_mul_of_one_le_of_one_le C.size
    (by exact_mod_cast Fintype.card_pos (α:=α)))

end GradeBounds

variable [Nonempty ι]

def dualKernel (Sec : LaxData.Sectors A.T) (U : PairM α ι) (P : Matrix ι ι ℂ)
    (i j : Fin (Sec.k+1)) :=
  killed (A:=A) Sec U P (perm (A:=A) Sec i) (perm (A:=A) Sec j)

lemma dual_singleton (Sec : LaxData.Sectors A.T) (U : PairM α ι) :
    dualKernel (A:=A) Sec U 1 = killed (A:=A) Sec U 1 := by
  funext i j
  have he : perm (A:=A) Sec j = 0 ↔ j = 0 := by
    exact ⟨fun he => (perm (A:=A) Sec).injective (he.trans (perm_zero (A:=A) Sec).symm),
      fun he => he ▸ perm_zero (A:=A) Sec⟩
  simp only [dualKernel,killed,he,dual_tracial]

theorem Graded.admissible (h : Graded (A:=A) Sec g D U)
    (C : GradeBounds (A:=A) Sec g D B r) (hU : Symmetric A U P) :
    C.grading.Admissible (killed (A:=A) Sec U P) (dualKernel (A:=A) Sec Uᴴ P) := by
  refine ⟨killed_nonneg hU.positive, hU.killed_row,
    fun _ _ => killed_nonneg hU.positive _ _, ?_, ?_, ?_⟩
  · intro i
    simp only [dualKernel,Equiv.sum_comp]
    exact hU.inverse.killed_row _
  · intro i j hij
    simp [killed, h.forward.kernel P i j hij]
  intro i j hij
  by_cases hi : i = 0
  · subst i
    rw [killed_zero hU.unitary]
    simp [dualKernel,killed,perm_zero]
  by_cases hj : j = 0
  · subst j
    rw [dualKernel,perm_zero,killed_zero hU.inverse.unitary]
    simp [killed]
  have hi' : σ i ≠ 0 := fun he => hi ((perm (A:=A) Sec).injective (he.trans (perm_zero (A:=A) Sec).symm))
  have hdi : 0 < |D i| := zero_lt_one.trans_le (C.lower i)
  have hdj : 0 < |D j| := zero_lt_one.trans_le (C.lower j)
  have hb := h.balance P i j hij
  rw [← sq_abs (D i), ← sq_abs (D j)] at hb
  simp only [GradeBounds.grading,dualKernel,killed,hj,hi',ite_false]
  field_simp
  linear_combination B^2 * hb

end Kpz.ThermalRegister
