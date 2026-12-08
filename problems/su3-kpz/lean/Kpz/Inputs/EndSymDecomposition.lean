import Kpz.Inputs.EndSymModules
import Kpz.Inputs.EndSymRank
import Kpz.Inputs.SymPowerAction
import Kpz.Rows.Finite.AuxAlg

noncomputable section
open Module Matrix TauCeti Kpz.Lax
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Kpz.Inputs

open Kpz.Rows.Finite

/-- The Casimir eigenspaces of an auxiliary algebra are irreducible and exhaust it once
the highest-root powers are nonzero and their minimum dimensions exhaust its dimension. -/
theorem endSym_decomposition {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (n t : ℕ) (L : GlRel A (n+2) t)
    (hnz : ∀ j ≤ t, L.g (i1 (by omega)) (iD (by omega)) ^ j ≠ 0)
    (hdim : finrank ℂ A = ((t+n+1).choose (n+1))^2)
    (hc : Function.Injective (fun j : Fin (t+1) => (GlRel.cD (n+2) j : ℂ))) :
    let E := fun j : ℕ => Module.End.eigenspace L.casL (GlRel.cD (n+2) j : ℂ)
    (⨆ j : Fin (t+1), E j) = ⊤ ∧
    (∀ j ≤ t, finrank ℂ (E j) + ((j+n).choose (n+1))^2 = ((j+n+1).choose (n+1))^2) ∧
    ∀ j ≤ t, ∀ W : Submodule ℂ A, W ≤ E j →
      (∀ a b, ∀ y ∈ W, adg L a b y ∈ W) → W = ⊥ ∨ W = E j := by
  let φ := glAction L.g L.comm
  letI := LieRingModule.compLieHom A φ
  letI := LieModule.compLieHom (R := ℂ) A φ
  have hact (a b : Fin (n+2)) (y : A) :
      ⁅(Matrix.single a b 1 : Matrix _ _ ℂ), y⁆ = adg L a b y := by
    change ⁅φ (Matrix.single a b 1), y⁆ = _
    rw [show φ (Matrix.single a b 1) = L.g a b from glAction_single _ _ _ _]
    rfl
  have hd : 2 ≤ n+2 := by omega
  let v (j : Fin (t+1)) := L.g (i1 hd) (iD hd) ^ (j : ℕ)
  let μ (j : Fin (t+1)) := fun i => ((endWeight n j.val).val i : ℂ)
  have hv (j : Fin (t+1)) : IsGlHighestWeightVector (μ j) (v j) := by
    apply isGlHighestWeightVector_iff.mpr
    refine ⟨hnz j (by omega), ?_, ?_⟩
    · intro a
      rw [hact, show adg L a a (v j) = _ from hw_weight L hd a j.val]
      congr 1
      change _ = (((if a.val = 0 then (j.val : ℤ) else 0) -
        (if a.val = n+1 then (j.val : ℤ) else 0) : ℤ) : ℂ)
      have h1 : a = i1 hd ↔ a.val = 0 := Fin.ext_iff
      have hD : a = iD hd ↔ a.val = n+1 := by simp [Fin.ext_iff, iD]
      by_cases ha : a.val = 0 <;> by_cases hb : a.val = n+1 <;> simp [h1, hD, ha, hb]
    · intro a b hab
      rw [hact]
      exact hw_raise L hd hab j.val
  let c (j : Fin (t+1)) : ℂ := GlRel.cD (n+2) j
  have heig (j : Fin (t+1)) : v j ∈ Module.End.eigenspace L.casL (c j) :=
    Module.End.mem_eigenspace_iff.mpr (hw_cas L hd j.val)
  have stable (j : Fin (t+1)) (a b : Fin (n+2)) (y : A)
      (hy : y ∈ Module.End.eigenspace L.casL (c j)) :
      ⁅(Matrix.single a b 1 : Matrix _ _ ℂ), y⁆ ∈ Module.End.eigenspace L.casL (c j) := by
    rw [hact, Module.End.mem_eigenspace_iff]
    change L.cas (adg L a b y) = _
    have hy' : L.cas y = c j • y := Module.End.mem_eigenspace_iff.mp hy
    rw [cas_adg, hy']
    simp [adg, mul_smul_comm, smul_mul_assoc, smul_sub]
  obtain ⟨htop, hr, hirr⟩ := glEigenspaces L.casL c hc stable μ v heig hv
    ((endWeight_rank_sum n t).trans hdim.symm)
  refine ⟨htop, ?_, ?_⟩
  · intro j hj
    exact (congrArg (· + ((j+n).choose (n+1))^2) (hr ⟨j, by omega⟩)).trans (endWeight_rank n j)
  · intro j hj W hw hs
    apply hirr ⟨j, by omega⟩ W hw
    intro a b y hy
    rw [hact]
    exact hs a b y hy

end Kpz.Inputs

