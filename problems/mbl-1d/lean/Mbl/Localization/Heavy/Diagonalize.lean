module

public import Mbl.Localization.Heavy.Matching
public import Mbl.Localization.Heavy.Block

/-!
# Exact diagonalization at one separating block

The split Hamiltonian can be diagonalized in any order and phase
convention, for instance using the eigenbases of the two smaller
intervals. One near-identity unitary then gives an exact eigenbasis
of the full system. Retaining the corrected energies gives a uniform
comparison of the two evolutions for all times.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {J : Type*} [Fintype J] [DecidableEq J] {H U V : Matrix J J ℂ} {E : J → ℝ}

omit [DecidableEq J] in
lemma coords_rotate (U V H : Matrix J J ℂ) :
    coords (V * U) H = coords U (coords V H) := by
  simp only [coords, star_mul, Matrix.mul_assoc]

lemma unitary_displacement (hv : V ∈ unitary (Matrix J J ℂ))
    (W : Matrix J J ℂ) : ‖star V * W - 1‖ ≤ ‖W - 1‖ + ‖V - 1‖ := by
  rw [← CStarRing.norm_mem_unitary_mul _ hv, Matrix.mul_sub, ← Matrix.mul_assoc,
    (Unitary.mem_iff.mp hv).2, one_mul, mul_one, norm_sub_rev V 1]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma coords_displacement (hv : V ∈ unitary (Matrix J J ℂ))
    (hu : U ∈ unitary (Matrix J J ℂ)) : ‖coords V U - U‖ ≤ 2 * ‖V - 1‖ := by
  rw [coords, ← CStarRing.norm_mem_unitary_mul _ hv, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, (Unitary.mem_iff.mp hv).2, one_mul,
    show U * V - V * U = U * (V-1) - (V-1)*U by noncomm_ring]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [CStarRing.norm_mem_unitary_mul _ hu, CStarRing.norm_mul_mem_unitary _ hu, two_mul]

/-- Once the energy corrections have been retained, the basis change
gives a comparison for every time. -/
theorem trajectory (hh : H.IsHermitian) (hu : U ∈ unitary (Matrix J J ℂ))
    (hv : V ∈ unitary (Matrix J J ℂ)) (he : coords (V * U) H = realDiag E) (t : ℝ) :
    ‖propagator H t - coords (star U) (propagator (realDiag E) t)‖ ≤ 2 * ‖V-1‖ := by
  rw [← he, ← coords_propagator ((unitary _).mul_mem hv hu), coords_rotate, coords_inv hu,
    norm_sub_rev]
  exact coords_displacement hv (propagator_unitary hh.isSelfAdjoint _)

variable {I : Type*} [DecidableEq I] [Fintype I]
    {σ : I → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {S T : Finset I} {D : Config σ → ℝ} {B K F : Op σ} {δ γ η : ℝ}

/-- A complete diagonalization step. The two gaps play distinct roles.
Here δ separates field energies and γ separates levels of the split
Hamiltonian, while η bounds the remainder of the first rotation. -/
theorem Block.diagonalize (h : Block S T D B K F δ)
    {U : Op σ} {E : Config σ → ℝ} (hu : U ∈ _root_.unitary (Op σ))
    (he : coords U (split D B K F) = realDiag E)
    (hg : ∀ i j, i ≠ j → γ ≤ |E i - E j|)
    (herr : splitCost δ B K ≤ η) (hsmall : 2*η < γ) :
    ∃ V ∈ _root_.unitary (Op σ), ∃ E' : Config σ → ℝ,
      coords (V * U) (realDiag D + K + F) = realDiag E' ∧
      (∀ i, |E i - E' i| ≤ η) ∧
      (∀ i j, i ≠ j → γ - 2*η ≤ |E' i - E' j|) ∧
      ‖V - 1‖ ≤ 4 * η / (γ-η) + 2 / δ * ‖B‖ := by
  let W := propagator (generator D B) 1
  let H := realDiag D + K + F
  have hrot : orbit (generator D B) H 1 = coords (star W) H := by
    rw [coords, star_star]
    rfl
  have hb : (coords (star W) H).IsHermitian := coords_hermitian _ h.total
  have hr : ‖split D B K F - coords (star W) H‖ ≤ η := by
    rw [norm_sub_rev, ← hrot]
    exact h.error.trans herr
  obtain ⟨P,hp,G,hp',hshift,hgap,hnear⟩ := match_unitary hu he hb hr hg hsmall
  refine ⟨star W * P,(_root_.unitary _).mul_mem (Unitary.star_mem h.unitary) hp,
    G,?_,hshift,hgap,?_⟩
  · rwa [Matrix.mul_assoc, coords_rotate]
  · exact (unitary_displacement h.unitary P).trans (add_le_add hnear h.distance)

/-- The ideal basis with its corrected energies is an all-time
approximation, including in the operator norm on the entire chain. -/
theorem Block.all_time (h : Block S T D B K F δ)
    {U : Op σ} {E : Config σ → ℝ} (hu : U ∈ _root_.unitary (Op σ))
    (he : coords U (split D B K F) = realDiag E)
    (hg : ∀ i j, i ≠ j → γ ≤ |E i - E j|)
    (herr : splitCost δ B K ≤ η) (hsmall : 2*η < γ) :
    ∃ E' : Config σ → ℝ, (∀ i, |E i - E' i| ≤ η) ∧
      ∀ t : ℝ, ‖propagator (realDiag D + K + F) t -
        coords (star U) (propagator (realDiag E') t)‖ ≤
        2 * (4 * η / (γ-η) + 2 / δ * ‖B‖) := by
  obtain ⟨V,hv,E',he',hshift,_,hnear⟩ := h.diagonalize hu he hg herr hsmall
  exact ⟨E',hshift,fun t => (trajectory h.total hu hv he' t).trans
    (mul_le_mul_of_nonneg_left hnear (by norm_num))⟩

end Mbl.Localization.Heavy
