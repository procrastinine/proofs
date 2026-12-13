module

public import Quench.Potts.Marks.Harmonic

/-!
# Real and imaginary time in the joint eigenbasis

Both evolutions are defined by matrix exponentiation of the chain
Hamiltonian. Choosing an orthonormal simultaneous basis is needed only
to evaluate the traces.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open scoped Matrix.Norms.Operator

theorem complex_exp_eigen {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} {v : I → ℂ} {c : ℂ} (he : A *ᵥ v = c • v) :
    NormedSpace.exp A *ᵥ v = Complex.exp c • v := by
  let F : Matrix I I ℂ →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M N => add_mulVec M N v
      map_smul' := fun z M => smul_mulVec z M v }
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map F F.continuous_of_finiteDimensional
  have h' := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  apply h.unique
  convert h' using 1
  funext k
  change (((k.factorial:ℂ)⁻¹ • A^k) *ᵥ v) = _
  rw [smul_mulVec,power_eigen he,smul_smul,smul_eq_mul]

/-- Evolution of a state through real time. -/
def unitary (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (t : ℝ) :=
  NormedSpace.exp ((-Complex.I * t) • (H (C := C) (finRotate n)).map Complex.ofReal)

omit [Nonempty C] in
theorem unitary_action (L : RowLine C (finRotate n)) (t : ℝ) :
    unitary C n t *ᵥ L.v = Complex.exp (-Complex.I * t * L.energy) • L.v := by
  refine complex_exp_eigen ?_
  rw [smul_mulVec,L.H_action, smul_smul]

/-- Use the bulk energy as the additive normalization for the Gibbs traces. -/
def heatMatrix (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (s : ℝ) :=
  heat (C := C) (finRotate n) (n * bulkEnergy C) s

def theta (L : RowLine C (finRotate n)) := n * bulkEnergy C - L.energy

theorem heat_action (L : RowLine C (finRotate n)) (s : ℝ) :
    (heatMatrix C n s).map Complex.ofReal *ᵥ L.v =
      (Real.exp (s * theta L) : ℂ) • L.v := by
  refine real_exp_eigen ?_ s
  have he : ((n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n)).map Complex.ofReal =
      ((n * bulkEnergy C : ℝ):ℂ) • (1 : Matrix X X ℂ) -
        (H (finRotate n)).map Complex.ofReal := by
    ext i j
    by_cases hi : i = j <;> simp [hi]
  rw [he,sub_mulVec,smul_mulVec,one_mulVec,L.H_action,theta,Complex.ofReal_sub,sub_smul]

theorem partition_pos (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (β : ℝ) :
    0 < trace (heatMatrix C n β) := heat_trace_pos _ _ _

end Quench.Potts.Kubo
end
