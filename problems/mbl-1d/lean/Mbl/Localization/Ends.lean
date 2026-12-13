module

public import Mbl.Localization.Contact
public import Mbl.Localization.SpinSupport

/-!
# Contact geometry and exact spin support

The two contacts consist of initial and final sets of sites. Inside
the bridge the spectral filters can introduce long hops. Each hopping
operator still avoids a contact if both of its endpoints avoid that
contact, since the Jordan–Wigner strings between them stay inside
the same interval.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

namespace Bridge

variable {I : Type*} {p : I → ℤ} {L R : Finset I} {i j : I} {H : Matrix I I ℝ}

/-- Two end regions with no possible nearest-neighbor bond between them. -/
structure Ends (p : I → ℤ) (L R : Finset I) : Prop where
  lo : ∀ i ∈ L, ∀ j ∉ L, p i < p j
  hi : ∀ i ∈ R, ∀ j ∉ R, p j < p i
  gap : ∀ i ∈ L, ∀ j ∈ R, 2 ≤ distance p i j

theorem Ends.disjoint (h : Ends p L R) : Disjoint L R := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  have := h.gap i hi i hj
  simp at this

theorem Ends.cross_zero (h : Ends p L R) (ha : PathMatrix p H)
    (i j : I) (hl : touches L i j) (hr : touches R i j) : H i j = 0 := by
  by_contra he
  have hd := ha i j he
  rcases hl with hi | hj <;> rcases hr with hi' | hj'
  · exact Finset.disjoint_left.mp h.disjoint hi hi'
  · exact (show ¬ (2 : ℕ) ≤ 1 by decide) ((h.gap i hi j hj').trans hd)
  · rw [distance_symm] at hd
    exact (show ¬ (2 : ℕ) ≤ 1 by decide) ((h.gap j hj i hi').trans hd)
  · exact Finset.disjoint_left.mp h.disjoint hj hj'

variable [Fintype I] [DecidableEq I]

/-- A contact whose exterior is an interval containing the other end. -/
def EndRegion (p : I → ℤ) (D : Finset I) : Prop :=
  (∀ i ∈ D, ∀ j ∉ D, p i < p j) ∨ (∀ i ∈ D, ∀ j ∉ D, p j < p i)

theorem EndRegion.interval {D : Finset I} (h : EndRegion p D) (hi : i ∉ D) (hj : j ∉ D) :
    ∃ c r, i ∈ window (distance p c) r ∧ j ∈ window (distance p c) r ∧
      window (distance p c) r ⊆ Finset.univ \ D := by
  have hl (he : ∀ k ∈ D, ∀ l ∉ D, p k < p l) (a b : I) (hab : p a ≤ p b)
      (ha : a ∉ D) : window (distance p b) (distance p b a) ⊆ Finset.univ \ D := by
    intro k hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hd => ?_⟩
    have hd' := he k hd a ha
    simp only [mem_window, distance] at hk
    omega
  have hr (he : ∀ k ∈ D, ∀ l ∉ D, p l < p k) (a b : I) (hab : p a ≤ p b)
      (hb : b ∉ D) : window (distance p a) (distance p a b) ⊆ Finset.univ \ D := by
    intro k hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hd => ?_⟩
    have hd' := he k hd b hb
    simp only [mem_window, distance] at hk
    omega
  rcases h with he | he <;> rcases le_total (p i) (p j) with hle | hle
  · exact ⟨j, distance p j i, by simp, by simp, hl he i j hle hi⟩
  · exact ⟨i, distance p i j, by simp, by simp, hl he j i hle hj⟩
  · exact ⟨i, distance p i j, by simp, by simp, hr he i j hle hj⟩
  · exact ⟨j, distance p j i, by simp, by simp, hr he j i hle hi⟩

/-- Vanishing of the hopping coefficients at an end implies exact
physical support away from the end, including all parity strings. -/
theorem EndRegion.lift_onSites {D : Finset I} (h : EndRegion p D) (hp : Function.Injective p)
    (hz : ∀ i j, touches D i j → H i j = 0) :
    OnSites (Finset.univ \ D) ((Spin.fermions hp).lift H : Op (fun _ : I => Bool)) := by
  unfold CAR.lift
  refine onSites_sum _ fun i _ => onSites_sum _ fun j _ => ?_
  by_cases he : touches D i j
  · rw [hz i j he, zero_smul]
    exact onSites_zero _
  · obtain ⟨_, _, hi, hj, hs⟩ := h.interval (i := i) (j := j)
      (fun h => he (Or.inl h)) (fun h => he (Or.inr h))
    apply Spin.supported_smul
    simp only [Spin.fermions, Spin.star_ladder]
    exact (Spin.ladder_pair_onSites hi hj _ _).mono hs

omit [DecidableEq I] in
/-- End contacts cut out by arbitrary integer coordinates. -/
theorem ends_of_thresholds (p : I → ℤ) (a b : ℤ) (hab : a + 2 ≤ b) :
    Ends p (Finset.univ.filter fun i => p i ≤ a) (Finset.univ.filter fun i => b ≤ p i) := by
  constructor
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intros
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intros
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, distance]
    intros
    omega

end Bridge

end Mbl.Localization
