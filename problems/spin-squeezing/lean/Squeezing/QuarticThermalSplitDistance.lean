module

public import Squeezing.QuarticThermalSplitLevels
public import Squeezing.QuarticThermalDistance

@[expose] public section

/-!
# Uniform comparison of Gibbs states at the same temperature

The Hamiltonians differ only on a thermally rare subspace. Since each
has a common eigenbasis with the others, the comparison holds for every
observable, whether or not it preserves that subspace.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators ChainProjection HybridCasimir HybridQuench HybridGibbs Conjecture
open Axial GuardHilbert Distance
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {l r : Edge → Fin N} {J : Edge → ℝ}

def rareWeight (N : ℕ) (β : ℝ) := ((N:ℝ)+1) * Real.exp (-β*((N:ℝ)/72))

namespace Levels

variable (s : Levels (base l r J) (1 - projector N))

theorem compare_split (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℝ} (hM : 0 ≤ M)
    {H : Op N} (E : Fin (2^N) → ℝ) (hE : ∀ i,H (s.B i) = (E i:ℂ) • s.B i)
    (hw : ∀ i, s.energy i ≤ E i) (he : ∀ i, ¬s.b i < 1 → E i = s.energy i)
    (A B : Op N) (hA : ∀ v, ‖v‖=1 → |expval A v| ≤ M)
    (hB : ∀ v, ‖v‖=1 → |expval B v| ≤ M)
    (hagree : ∀ i, ¬s.b i < 1 → expval A (s.B i) = expval B (s.B i)) :
    |gibbs (split l r J) A β - gibbs H B β| ≤ 2*M*rareWeight N β := by
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [gibbs_diagonal _ _ _ _ _ s.split_eigen,gibbs_diagonal _ _ _ _ _ hE]
  apply le_trans _ (mul_le_mul_of_nonneg_left (s.split_rare hN hcut hβ)
    (by positivity : 0 ≤ 2*M))
  apply rare (U := s.weight β) (V := boltzmann E β)
    (F := fun i => expval A (s.B i)) (G := fun i => expval B (s.B i)) _
    (fun i => Real.exp_pos _) _ (fun i => hA _ (s.B.norm_eq_one i))
    (fun i => hB _ (s.B.norm_eq_one i))
  · intro i hi
    exact ⟨by rw [boltzmann,weight,he i hi],hagree i hi⟩
  · intro i
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hw i) (neg_nonpos.mpr hβ))

theorem compare_reference (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℝ} (hM : 0 ≤ M)
    (A B : Op N) (hA : ∀ v, ‖v‖=1 → |expval A v| ≤ M)
    (hB : ∀ v, ‖v‖=1 → |expval B v| ≤ M)
    (hagree : ∀ i, ¬s.b i < 1 → expval A (s.B i) = expval B (s.B i)) :
    |gibbs (shifted l r J) A β - gibbs (magnet l r J 1) B β| ≤ 4*M*rareWeight N β := by
  have h₁ := s.compare_split hN hcut hβ hM s.aligned s.shifted_eigen
    s.aligned_ge s.aligned_eq A A hA hA (fun _ _ => rfl)
  have h₂ := s.compare_split hN hcut hβ hM s.reference s.reference_eigen
    s.reference_ge s.reference_eq A B hA hB hagree
  rw [abs_sub_comm] at h₁
  apply (abs_sub_le _ (gibbs (split l r J) A β) _).trans
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Levels

/-- The bound is uniform over operator-norm bounded observables, with no
translation or spin symmetry required of the observable. -/
theorem split_compare (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) (A : Op N) :
    |gibbs (split l r J) A β - gibbs (magnet l r J 1) A β| ≤
      2*‖A‖*rareWeight N β := by
  obtain ⟨s⟩ := split_levels l r J
  exact s.compare_split hN hcut hβ (norm_nonneg A) s.reference s.reference_eigen
    s.reference_ge s.reference_eq _ _ (norm_bound A) (norm_bound A) (fun _ _ => rfl)

theorem shifted_compare (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) (A : Op N) :
    |gibbs (shifted l r J) A β - gibbs (magnet l r J 1) A β| ≤
      4*‖A‖*rareWeight N β := by
  obtain ⟨s⟩ := split_levels l r J
  exact s.compare_reference hN hcut hβ (norm_nonneg A) A A
    (norm_bound A) (norm_bound A) (fun _ _ => rfl)

theorem split_energy_compare (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℝ} (hM : 0 ≤ M)
    (h₀ : ∀ v, ‖v‖=1 → |expval (split l r J) v| ≤ M)
    (h₁ : ∀ v, ‖v‖=1 → |expval (magnet l r J 1) v| ≤ M) :
    |gibbs (split l r J) (split l r J) β - gibbs (magnet l r J 1) (magnet l r J 1) β| ≤
      2*M*rareWeight N β := by
  obtain ⟨s⟩ := split_levels l r J
  apply s.compare_split hN hcut hβ hM s.reference s.reference_eigen
    s.reference_ge s.reference_eq _ _ h₀ h₁
  intro i hi
  exact (level_expval _ _ _ (s.B.norm_eq_one i) (s.split_eigen i)).trans
    ((s.reference_eq i hi).symm.trans
      (level_expval _ _ _ (s.B.norm_eq_one i) (s.reference_eigen i)).symm)

theorem shifted_energy_compare (hN : 256 ≤ N) (hcut : Polarized.favorable l r J)
    {β : ℝ} (hβ : 0 ≤ β) {M : ℝ} (hM : 0 ≤ M)
    (h₀ : ∀ v, ‖v‖=1 → |expval (shifted l r J) v| ≤ M)
    (h₁ : ∀ v, ‖v‖=1 → |expval (magnet l r J 1) v| ≤ M) :
    |gibbs (shifted l r J) (shifted l r J) β - gibbs (magnet l r J 1) (magnet l r J 1) β| ≤
      4*M*rareWeight N β := by
  obtain ⟨s⟩ := split_levels l r J
  apply s.compare_reference hN hcut hβ hM _ _ h₀ h₁
  intro i hi
  exact (level_expval _ _ _ (s.B.norm_eq_one i) (s.shifted_eigen i)).trans
    (((s.aligned_eq i hi).trans (s.reference_eq i hi).symm).trans
      (level_expval _ _ _ (s.B.norm_eq_one i) (s.reference_eigen i)).symm)

end Squeezing.QuarticThermal
