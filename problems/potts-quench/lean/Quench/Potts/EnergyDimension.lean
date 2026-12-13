module

public import Quench.Potts.Rectangles.FirstMultiplicity

/-!
# Counting the exact dimension of an eigenspace of the lattice Hamiltonian
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ}
  {e : ℝ} {y : (Fin n → C) → ℂ} {i : Fin n → C} (S : RowSpectrum C n)

/-- The subspace of all energy eigenvectors at energy e. -/
def energySpace (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (e : ℝ) :=
  Module.End.eigenspace (Matrix.toLin' ((H (finRotate n) (C := C)).map Complex.ofReal)) (e:ℂ)

omit [Nonempty C] in
theorem mem_energySpace :
    y ∈ energySpace C n e ↔
      (H (finRotate n)).map Complex.ofReal *ᵥ y = (e:ℂ) • y := by
  rw [energySpace,Module.End.mem_eigenspace_iff,toLin'_apply]

omit [Nonempty C] in
theorem RowSpectrum.energy_dimension (e : ℝ) :
    Module.finrank ℂ (energySpace C n e) = #{i | (S.line i).energy = e} := by
  let s : Finset (Fin n → C) := {i | (S.line i).energy = e}
  let v : s → ((Fin n → C) → ℂ) := S.basis ∘ Subtype.val
  have hv : LinearIndependent ℂ v :=
    S.basis.linearIndependent.comp _ Subtype.val_injective
  have h : energySpace C n e = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · intro y hy
      rw [mem_energySpace] at hy
      rw [← S.basis.sum_repr y]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h₀ : S.basis.repr y i = 0
      · rw [h₀,zero_smul]
        exact Submodule.zero_mem _
      have hs : i ∈ s := mem_filter.mpr ⟨mem_univ _,S.energy_component hy h₀⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,hs⟩,rfl⟩))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have hi := (mem_filter.mp i.property).2
    change S.basis i.val ∈ energySpace C n e
    rw [mem_energySpace,← S.vec,(S.line i.val).H_action,hi]
  rw [h,finrank_span_eq_card hv,Fintype.card_coe]

end Quench.Potts
end
