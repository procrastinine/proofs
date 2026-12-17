import Kpz.ThermalCurrent.VertexPowerScalar

/-!
# Three slope classes for an adjoint tensor product

Suppose each highest weight has a correction from a fixed finite
weight list. Pairing with a cominuscule weight gives the slopes
−1, 0, 1. Equal highest weights in either outer class give a
single coupling eigenvalue there, with no condition on the number
of different eigenvalues in the middle class.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J}

variable {γ : Type} [Fintype γ] [DecidableEq γ] {B : Rep G γ}
    {Q : PairSpectrum A B J} {μ : I → L → ℝ} {cB : ℝ}

/-- A list of possible offsets from the growing highest weight. -/
structure PowerSpectrum (Q : PairSpectrum A B J) (s : ℕ)
    (ω ρ : L → ℝ) (μ : I → L → ℝ) (cB : ℝ) where
  label : J → I
  casimir : ∀ j, Q.x j =
    (rootCasimir ρ ((s:ℝ) • ω + μ (label j)) - rootCasimir ρ ((s:ℝ) • ω) - cB)/2

namespace PowerSpectrum

def weightRadius (ρ : L → ℝ) (μ : I → L → ℝ) (cB : ℝ) :=
  ∑ i, |(rootCasimir ρ (μ i) - cB)/2|

theorem weightRadius_nonneg (ρ : L → ℝ) (μ : I → L → ℝ) (cB : ℝ) :
    0 ≤ weightRadius ρ μ cB := sum_nonneg (fun _ _ => abs_nonneg _)

omit [Fintype I] in
theorem expansion (D : PowerSpectrum Q s ω ρ μ cB) (j : J) :
    Q.x j = (ω ⬝ᵥ μ (D.label j)) * s + (rootCasimir ρ (μ (D.label j)) - cB)/2 := by
  rw [D.casimir,rootCasimir_translate]
  ring

/-- The phase slopes are fixed by the weights of the smaller factor. -/
theorem slopes (D : PowerSpectrum Q s ω ρ μ cB)
    (hm : ∀ i, ω ⬝ᵥ μ i = -1 ∨ ω ⬝ᵥ μ i = 0 ∨ ω ⬝ᵥ μ i = 1)
    (ho : ∀ i j, ω ⬝ᵥ μ i = ω ⬝ᵥ μ j → ω ⬝ᵥ μ i ≠ 0 → μ i = μ j) :
    ∃ g : J → ℤ, (∀ j, -1 ≤ g j ∧ g j ≤ 1) ∧
      (∀ i j, g i = g j → g i ≠ 0 → Q.x i = Q.x j) ∧
      ∀ j, |Q.x j - (g j:ℝ)*s| ≤ weightRadius ρ μ cB := by
  have hs (j : J) : ∃ k : ℤ, (-1 ≤ k ∧ k ≤ 1) ∧ ω ⬝ᵥ μ (D.label j) = k := by
    rcases hm (D.label j) with h | h | h
    · exact ⟨-1,by decide,by simpa using h⟩
    · exact ⟨0,by decide,by simpa using h⟩
    exact ⟨1,by decide,by simpa using h⟩
  choose g hg he using hs
  refine ⟨g,hg,?_,?_⟩
  · intro i j h hn
    have hh := ho (D.label i) (D.label j) (by rw [he,he,h])
      (by rw [he]; exact_mod_cast hn)
    rw [D.casimir,D.casimir,hh]
  intro j
  rw [D.expansion,he,add_sub_cancel_left]
  exact single_le_sum (f:=fun i => |(rootCasimir ρ (μ i) - cB)/2|)
    (fun _ _ => abs_nonneg _) (mem_univ (D.label j))

end PowerSpectrum
end Kpz.ThermalCurrent
