module

public import Mbl.Localization.FockBasis

/-!
# Complete diagonalization of the exchange chain

Every occupation string occurs as a label in a unitary eigenbasis. Its
energy is the sum of the occupied one-particle energies. Relabeling the
one-particle modes to put concentrated modes near their centers preserves
the total number of occupied sites. The corresponding conserved signs
are the conjugates of the original physical spins by this one unitary.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {H : Matrix I I ℝ}

namespace CAR

/-- A real orthogonal change of modes preserves total occupation. -/
theorem localized_number {B : Type*} [CStarAlgebra B] (F : CAR I B) (U : Modes H) :
    ∑ i, occupation ((F.localized U).c i) = ∑ i, occupation (F.c i) := by
  let V : Modes (1 : Matrix I I ℝ) :=
    { energy := fun _ => 1
      entry := U.entry
      eigen := by intro a; simp
      orthogonal := U.orthogonal
      complete := U.complete }
  have he := F.diagonalization V
  change F.lift 1 = ∑ i, (1 : ℝ) • occupation ((F.rotate U).c i) at he
  have ht : F.lift 1 = ∑ i, occupation (F.c i) := by
    simp [lift, Matrix.one_apply, ite_smul, occupation]
  simp only [ht, one_smul] at he
  exact (Equiv.sum_comp U.assignment (fun i => occupation ((F.rotate U).c i))).trans he.symm

end CAR

namespace Spin

/-- Total number of up spins. -/
def totalNumber (I : Type*) [DecidableEq I] [Fintype I] : Operator I :=
  ∑ i, bit i

theorem localized_number (hp : Function.Injective p) (U : Modes H) :
    ∑ i, occupation (((fermions hp).localized U).c i) = totalNumber I := by
  simp only [CAR.localized_number, bit_eq hp, totalNumber]

theorem FockBasis.preserves_number {hp : Function.Injective p} {U : Modes H}
    {W : Operator I} (hW : FockBasis ((fermions hp).localized U) W) :
    Commute (totalNumber I) W := by
  have ht : coords W (totalNumber I) = totalNumber I := by
    calc
      _ = coords W (∑ i, occupation (((fermions hp).localized U).c i)) := by
        rw [localized_number hp U]
      _ = _ := by simp only [totalNumber, ← hW.number, coords, Matrix.mul_sum, Matrix.sum_mul]
  change totalNumber I * W = W * totalNumber I
  conv_rhs => rhs; rw [← ht]
  rw [coords, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (Unitary.mem_iff.mp hW.unitary).2, one_mul]

/-- Diagonalization with the original ordering of the one-particle
eigenvalues, convenient for recovering exact spectral gaps. -/
theorem exists_ordered_diagonalizer (hp : Function.Injective p) (ha : PathMatrix p H)
    (U : Modes H) : ∃ W : Operator I, W ∈ unitary (Operator I) ∧
      coords W (exchange H) = realDiag (energy U.energy) := by
  have hv : ((fermions hp).rotate U).Vacuum (vacuum I) := by
    refine ⟨vacuum_unit, fun i => ?_⟩
    change (fermions hp).wave (U.entry i) *ᵥ vacuum I = _
    simp only [CAR.wave, Matrix.sum_mulVec, Matrix.smul_mulVec, vacuum_empty hp, smul_zero,
      Finset.sum_const_zero]
  obtain ⟨W, hW⟩ := exists_fockBasis hv
  refine ⟨W, hW.unitary, ?_⟩
  rw [exchange_eq hp ha, CAR.diagonalization _ U]
  exact hW.energy _

/-- Complete diagonalization in the mode order selected by localization. -/
structure Diagonalizes (hp : Function.Injective p) (U : Modes H) (W : Operator I) : Prop where
  unitary : W ∈ _root_.unitary (Operator I)
  levels : coords W (exchange H) = realDiag (energy (fun i => U.energy (U.assignment i)))
  sign : ∀ i, coords W (dressedSpin hp U i) = siteZ i
  number : Commute (totalNumber I) W

/-- A single particle-number-preserving eigenbasis identifies every
conserved sign with a distinct physical bit. -/
theorem exists_diagonalizer (hp : Function.Injective p) (ha : PathMatrix p H)
    (U : Modes H) : ∃ W, Diagonalizes hp U W := by
  obtain ⟨W, hW⟩ := exists_fockBasis (localized_vacuum hp U)
  refine ⟨W, hW.unitary, ?_, hW.sign, hW.preserves_number⟩
  rw [exchange_eq hp ha, CAR.localized_diagonalization _ U]
  exact hW.energy _

/-- A choice of full eigenbasis, valid also for repeated levels. -/
def diagonalizer (hp : Function.Injective p) (ha : PathMatrix p H)
    (U : Modes H) : Operator I := (exists_diagonalizer hp ha U).choose

theorem diagonalizer_spec (hp : Function.Injective p) (ha : PathMatrix p H)
    (U : Modes H) : Diagonalizes hp U (diagonalizer hp ha U) :=
  (exists_diagonalizer hp ha U).choose_spec

end Spin

end Mbl.Localization
