import Kpz.ThermalRegister.Diagonal
import Kpz.ThermalState.MarkInvariant

/-!
# Products of thermal blocks

The register meets the rightmost block first. To bound the total
mass that remains after a sweep, we therefore propagate the test
backwards along the list of blocks.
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


open Kpz.Experiment Kpz.Singlet

theorem propagate_append (p : ℕ → ι → ι → ℝ) (x : ι → ℝ) (ks js : List ℕ) :
    propagate p x (ks ++ js) = propagate p (propagate p x js) ks := by
  induction ks with
  | nil => rfl
  | cons j ks ih => rw [List.cons_append, propagate, propagate, ih]

theorem transfer_one [Nonempty ι] (F : Module.End ℂ (Matrix α α ℂ)) :
    transfer (1 : Matrix (α × ι) (α × ι) ℂ) 1 F = F := by
  refine LinearMap.ext fun X => ?_
  rw [transfer_apply, vcj_apply, map_one, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, liftL_kron, vadj_apply, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, trR_kron_one]

variable [NeZero d] [Nonempty α]
  {η : Bond d} {R : Gate α d}

variable {e : ℕ} [NeZero e] {ξ : Bond e} {Q : Gate α e} {β : ℝ}

def stepKernel (η : Bond e) (β : ℝ) (R : Gate α e) (Sec : LaxData.Sectors A.T)
    (j : ℕ) := killed (A := A) Sec R.Ug (state η β j)

def reverseKernel (η : Bond e) (β : ℝ) (R : Gate α e) (Sec : LaxData.Sectors A.T)
    (j : ℕ) := killed (A := A) Sec R.Ugᴴ (state η β j)

/-- The register calculation needs only simultaneous rotation symmetry on each
block and on its finite products. In particular the physical rotation on a
group of sites may be reducible. -/
structure SymmetricBlocks (A : Rep S.𝔤 α) (ξ : Bond e) (β : ℝ) (Q : Gate α e) : Prop where
  single : ∀ j, Symmetric A Q.Ug (state ξ β j)
  product : ∀ js, Symmetric A Q.Ug (chain ξ β js).mat

section
variable (h : SymmetricBlocks A ξ β Q)
include h

theorem SymmetricBlocks.transfer_chain (js : List ℕ) (f : Fin (Sec.k+1) → ℝ) (hf : f 0 = 0) :
    transfer Q.Ug (chain ξ β js).mat (sectorTest Sec f) =
      sectorTest Sec (propagate (stepKernel (A := A) ξ β Q Sec) f js.reverse) := by
  induction js generalizing f with
  | nil =>
    change transfer (Q.Ug (r:=0)) 1 (sectorTest Sec f) = sectorTest Sec f
    rw [← Q.Uk_eq_Ug, Gate.Uk, transfer_one]
  | cons j js ih =>
    change transfer Q.Ug (tensor (state ξ β j) (chain ξ β js).mat) _ = _
    have h := h.single j
    rw [transfer_compose, h.kill hf, ih _ (h.kill_zero f), List.reverse_cons, propagate_append]
    rfl

theorem SymmetricBlocks.chain_kernel (js : List ℕ) (i : Fin (Sec.k+1)) :
    ∑ j, killed (A := A) Sec Q.Ug (chain ξ β js).mat i j =
      propagate (stepKernel (A := A) ξ β Q Sec) (active (A := A) Sec) js.reverse i := by
  have hz : active (A := A) Sec 0 = 0 := by simp [active]
  have heq := h.transfer_chain (Sec:=Sec) js _ hz
  rw [(h.product js).kill hz] at heq
  rw [← killed_active, sectorTest_injective Sec heq]

end

variable (he : η.h = toCfg S.h) (hr : Rotates R A S.V) (β : ℝ)
include he hr

theorem symmetric_state (j : ℕ) : Symmetric A R.Ug (state η β j) :=
  sweep_symmetric hr (interval_invariant he S.h_inv β j) (state_positive _ _ _)
    (state_normalized _ _ _)

theorem symmetric_chain (js : List ℕ) : Symmetric A R.Ug (chain η β js).mat :=
  sweep_symmetric hr (chain_invariant he S.h_inv β js) (chain η β js).nonneg
    (chain η β js).normalized

theorem symmetric_blocks : SymmetricBlocks A η β R :=
  ⟨symmetric_state he hr β, symmetric_chain he hr β⟩

theorem transfer_chain (js : List ℕ) (f : Fin (Sec.k+1) → ℝ) (hf : f 0 = 0) :
    transfer R.Ug (chain η β js).mat (sectorTest Sec f) =
      sectorTest Sec (propagate (stepKernel (A := A) η β R Sec) f js.reverse) :=
  (symmetric_blocks he hr β).transfer_chain js f hf

theorem chain_kernel (js : List ℕ) (i : Fin (Sec.k+1)) :
    ∑ j, killed (A := A) Sec R.Ug (chain η β js).mat i j =
      propagate (stepKernel (A := A) η β R Sec) (active (A := A) Sec) js.reverse i :=
  (symmetric_blocks he hr β).chain_kernel js i

end Kpz.ThermalRegister
