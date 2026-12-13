module

public import Mbl.Heisenberg.Locality.Embed

/-!
# Splitting the open Heisenberg Hamiltonian

The Pauli matrices and bond transpositions agree under the canonical
inclusions. For a smaller volume, the difference between the full and
the decoupled Hamiltonians is exactly the sum of the crossing bonds.
The fields have no effect on this boundary operator.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

variable {Λ Γ : Finset ℤ} {i : ℤ}

theorem restrictConfig_ext (h : Λ ⊆ Γ) {x y : Config Γ}
    (hin : restrictConfig h x = restrictConfig h y)
    (hout : ∀ j : ↥Γ, j.val ∉ Λ → x j = y j) : x = y := by
  funext j
  by_cases hj : j.val ∈ Λ
  · exact congrFun hin ⟨j.val,hj⟩
  · exact hout j hj

theorem embed_diagonal (h : Λ ⊆ Γ) (f : Config Λ → ℂ) :
    embed h (Matrix.diagonal f) = Matrix.diagonal (fun x => f (restrictConfig h x)) := by
  ext x y
  rw [embed_apply]
  by_cases he : x = y
  · subst y
    simp
  rw [diagonal_apply_ne _ he]
  split
  · rename_i ho
    exact diagonal_apply_ne _ (fun hi => he (restrictConfig_ext h hi ho))
  · rfl

theorem embed_Z (h : Λ ⊆ Γ) (hi : i ∈ Λ) : embed h (Z Λ i) = Z Γ i := by
  rw [Z, dite_eq_left hi, Z, dite_eq_left (h hi), Ising.siteZ, realDiag, embed_diagonal]
  rfl

theorem restrictConfig_swapSites (h : Λ ⊆ Γ) (i j : ↥Λ) (x : Config Γ) :
    restrictConfig h (swapSites (siteInclusion h i) (siteInclusion h j) x) =
      swapSites i j (restrictConfig h x) := by
  funext k
  change x (Equiv.swap _ _ (siteInclusion h k)) = x (siteInclusion h (Equiv.swap i j k))
  by_cases hi : k = i
  · subst k
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases hj : k = j
  · subst k
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hki : siteInclusion h k ≠ siteInclusion h i := fun e => hi ((siteInclusion h).injective e)
  have hkj : siteInclusion h k ≠ siteInclusion h j := fun e => hj ((siteInclusion h).injective e)
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
    Equiv.swap_apply_of_ne_of_ne hi hj]

theorem embed_swapOp (h : Λ ⊆ Γ) (i j : ↥Λ) :
    embed h (swapOp i j) = swapOp (siteInclusion h i) (siteInclusion h j) := by
  ext x y
  have ho (k : ↥Γ) (hk : k.val ∉ Λ) :
      swapSites (siteInclusion h i) (siteInclusion h j) x k = x k := by
    have hi : k ≠ siteInclusion h i := fun he => hk (he.symm ▸ i.property)
    have hj : k ≠ siteInclusion h j := fun he => hk (he.symm ▸ j.property)
    change x (Equiv.swap _ _ k) = x k
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have he : ((∀ k : ↥Γ, k.val ∉ Λ → x k = y k) ∧
      swapSites i j (restrictConfig h x) = restrictConfig h y) ↔
      swapSites (siteInclusion h i) (siteInclusion h j) x = y := by
    rw [← restrictConfig_swapSites]
    constructor
    · exact fun p => restrictConfig_ext h p.2 fun k hk => (ho k hk).trans (p.1 k hk)
    · rintro rfl
      exact ⟨fun k hk => (ho k hk).symm, rfl⟩
  rw [embed_apply]
  simp only [swapOp, Matrix.of_apply, ← ite_and, he]

theorem embed_exchange (h : Λ ⊆ Γ) (hi : i ∈ Λ) (hj : i + 1 ∈ Λ) :
    embed h (exchange Λ i) = exchange Γ i := by
  rw [exchange, dite_eq_left ⟨hi,hj⟩, exchange, dite_eq_left ⟨h hi,h hj⟩, map_sub,
    map_smul, map_smul, embed_swapOp, map_one]
  rfl

/-- A crossing bond is indexed by its left endpoint. -/
def crossing (Λ Γ : Finset ℤ) : Finset ℤ :=
  Γ.filter fun i => i+1 ∈ Γ ∧ ¬(i ∈ Λ ↔ i+1 ∈ Λ)

@[simp] theorem mem_crossing :
    i ∈ crossing Λ Γ ↔ i ∈ Γ ∧ i+1 ∈ Γ ∧ ¬(i ∈ Λ ↔ i+1 ∈ Λ) := mem_filter

def contact (Λ Γ : Finset ℤ) : Op Γ := ∑ i ∈ crossing Λ Γ, exchange Γ i

theorem contact_norm_le (Λ Γ : Finset ℤ) : ‖contact Λ Γ‖ ≤ (crossing Λ Γ).card := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_card_nsmul (crossing Λ Γ) (fun i => ‖exchange Γ i‖) 1
    (fun i _ => exchange_norm_le Γ i)

theorem embed_H (h : Λ ⊆ Γ) (W : ℝ) (ω : ℤ → ℝ) :
    embed h (H Λ W ω) =
      ∑ i ∈ Γ, if i ∈ Λ then
        (if i+1 ∈ Λ then exchange Γ i else 0) + ((W * ω i / 2 : ℝ) : ℂ) • Z Γ i else 0 := by
  rw [H, map_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
  refine sum_congr rfl fun i hi => ?_
  rw [map_add, map_smul, embed_Z h hi]
  by_cases hj : i+1 ∈ Λ
  · rw [ite_eq_left hj, embed_exchange h hi hj]
  · rw [ite_eq_right hj, exchange, dite_eq_right (fun p => hj p.2), map_zero]

/-- The split is valid for arbitrary finite sets of sites. -/
theorem H_split (h : Λ ⊆ Γ) (W : ℝ) (ω : ℤ → ℝ) :
    H Γ W ω = embed h (H Λ W ω) + embed sdiff_subset (H (Γ \ Λ) W ω) + contact Λ Γ := by
  rw [H, embed_H, embed_H, contact, crossing, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hj : i+1 ∈ Γ
  · by_cases h₀ : i ∈ Λ <;> by_cases h₁ : i+1 ∈ Λ <;>
      simp [hi, hj, h₀, h₁, add_comm]
  · have hn : i+1 ∉ Λ := fun h₁ => hj (h h₁)
    have hz : exchange Γ i = 0 := by simp [exchange,hj]
    by_cases h₀ : i ∈ Λ <;> simp [hi,hj,h₀,hn,hz]

end Mbl.Heisenberg
