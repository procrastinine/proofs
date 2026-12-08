import Kpz.Inputs.EndSymHighest
import Kpz.Inputs.EndSymSaturation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis

noncomputable section
open Module Matrix TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Kpz.Inputs

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule (Matrix (Fin n) (Fin n) ℂ) M]
  [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) M] [FiniteDimensional ℂ M]

/-- Invariance under the matrix units suffices for Lie invariance. -/
def stableUnits (W : Submodule ℂ M)
    (stable : ∀ a b : Fin n, ∀ y ∈ W, ⁅(Matrix.single a b 1 : Matrix _ _ ℂ), y⁆ ∈ W) :
    LieSubmodule ℂ (Matrix (Fin n) (Fin n) ℂ) M where
  __ := W
  lie_mem := by
    intro x y hy
    induction x using Matrix.induction_on' with
    | h_zero => simpa using W.zero_mem
    | h_add a b ha hb => rw [add_lie]; exact W.add_mem ha hb
    | h_std_basis i j c =>
      have h : Matrix.single i j c = c • (Matrix.single i j 1 : Matrix _ _ ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [h, smul_lie]
      exact W.smul_mem c (stable i j y hy)

/-- Distinct eigenvalues and highest vectors whose minimum dimensions sum to the dimension
of the ambient space give a complete decomposition into irreducible eigenspaces. -/
theorem glEigenspaces {ι : Type*} [Fintype ι] (D : Module.End ℂ M) (c : ι → ℂ)
    (hc : Function.Injective c)
    (stab : ∀ i, ∀ a b : Fin n, ∀ y ∈ D.eigenspace (c i),
      ⁅(Matrix.single a b 1 : Matrix _ _ ℂ), y⁆ ∈ D.eigenspace (c i))
    (μ : ι → Fin n → ℂ) (v : ι → M) (heig : ∀ i, v i ∈ D.eigenspace (c i))
    (hv : ∀ i, IsGlHighestWeightVector (μ i) (v i))
    (dim : ∑ i, finrank ℂ (glIrreducible n (μ i)) = finrank ℂ M) :
    (⨆ i, D.eigenspace (c i)) = ⊤ ∧
    (∀ i, finrank ℂ (D.eigenspace (c i)) = finrank ℂ (glIrreducible n (μ i))) ∧
    ∀ i, ∀ W : Submodule ℂ M, W ≤ D.eigenspace (c i) →
      (∀ a b : Fin n, ∀ y ∈ W, ⁅(Matrix.single a b 1 : Matrix _ _ ℂ), y⁆ ∈ W) →
      W = ⊥ ∨ W = D.eigenspace (c i) := by
  let E i := stableUnits (D.eigenspace (c i)) (stab i)
  have hw i := highestWeight_subtype (E i) (hv i) (heig i)
  have lower (i : ι) : finrank ℂ (glIrreducible n (μ i)) ≤ finrank ℂ (E i) :=
    finrank_glIrreducible_le (M := E i) (hw i)
  obtain ⟨htop, hr⟩ := eigenspaces_of_finrank_sum D c hc _ lower dim
  refine ⟨htop, hr, ?_⟩
  intro i W hW stable
  let P := stableUnits W stable
  let Q := P.comap (E i).incl
  rcases eq_bot_or_top_of_highestWeight_finrank (hw i) (hr i) Q with h | h
  · left
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : (⟨x,hW hx⟩ : E i) ∈ Q := hx
    rw [h] at hx'
    exact congrArg Subtype.val (show (⟨x,hW hx⟩ : E i) = 0 from hx')
  · right
    refine le_antisymm hW ?_
    intro x hx
    have h' : (⟨x,hx⟩ : E i) ∈ Q := by rw [h]; trivial
    exact h'

end Kpz.Inputs
