module

public import Squeezing.RadiusLift

@[expose] public section

/-!
# Orthogonal sectors indexed by one reversed spin
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open HybridProduct

/-- Choose one reversed spin from each nontrivial label of the x basis. -/
def selected (b : Config N) (i : Fin N) : Prop :=
  ∃ h : ∃ j, b j = false, i = h.choose

theorem selected_flip {b : Config N} {i : Fin N} (h : selected b i) : b i = false := by
  obtain ⟨h,rfl⟩ := h
  exact h.choose_spec

theorem selected_unique {b : Config N} {i j : Fin N} (hi : selected b i)
    (hj : selected b j) : i = j := by
  obtain ⟨h,rfl⟩ := hi
  exact hj.choose_spec.symm

theorem selected_or_up (b : Config N) : (∃ i, selected b i) ∨ b = fun _ => true := by
  by_cases h : ∃ j, b j = false
  · exact Or.inl ⟨_,h,rfl⟩
  push Not at h
  right
  exact funext fun j => Bool.eq_true_of_not_eq_false (h j)

open scoped Classical in
def sector (i : Fin N) : Space N →ₗ[ℂ] Space N :=
  ∑ b : Config N with selected b i,
    (innerSL ℂ (ket b)).toLinearMap.smulRight (ket b)

open scoped Classical in
theorem sector_inner (i : Fin N) (b : Config N) (v : Space N) :
    ⟪ket b,sector i v⟫_ℂ = if selected b i then ⟪ket b,v⟫_ℂ else 0 := by
  simp [sector,LinearMap.sum_apply,inner_sum,inner_smul_right,ket_inner]

theorem sector_occ (i : Fin N) (v : Space N) : ‖sector i v‖ ≤ ‖occ i v‖ := by
  classical
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←DiffuseSpin.ket_parseval (sector i v),←DiffuseSpin.ket_parseval (occ i v)]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [sector_inner]
  split
  · rename_i h
    rw [move (occ_star i),occ_ket,selected_flip h]
    norm_num [ThermalQuench.sgn]
  simp

theorem sectors_mass (v : Space N) :
    (∑ i, ‖sector i v‖^2) + ‖⟪plusX N,v⟫_ℂ‖^2 = ‖v‖^2 := by
  classical
  let u : Config N := fun _ => true
  have he : ‖⟪plusX N,v⟫_ℂ‖^2 = ∑ b : Config N, if b=u then ‖⟪ket b,v⟫_ℂ‖^2 else 0 := by
    simp [u,ket_up]
  rw [he]
  simp only [←DiffuseSpin.ket_parseval (sector _ _),sector_inner]
  rw [Finset.sum_comm,←Finset.sum_add_distrib,←DiffuseSpin.ket_parseval v]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases selected_or_up b with ⟨i,hi⟩|h
  · have hb : b ≠ u := by
      intro hu
      have hh := selected_flip hi
      rw [hu] at hh
      cases hh
    rw [ite_eq_right hb,add_zero,Finset.sum_eq_single i]
    · rw [ite_eq_left hi]
    · intro j _ hj
      simp [show ¬ selected b j from fun h => hj (selected_unique h hi)]
    simp
  have hh (i : Fin N) : ¬ selected b i := fun hi => by
    have hf := selected_flip hi
    rw [h] at hf
    cases hf
  rw [ite_eq_left (show b = u from h)]
  simp [hh]

theorem sectors_le (v : Space N) : ∑ i, ‖sector i v‖^2 ≤ ‖v‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (sectors_mass v)

end Squeezing.Radius
