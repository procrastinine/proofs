module

public import Mbl.Jacobi.MobileGeometry
public import Mbl.Probability.Projection

/-!
# Passing from the physical fields to mobile potentials

For each mobile potential, choose one field coordinate which leaves
the other mobile potentials fixed. The conditional concentration
bound passes to the joint law of the potentials. The same coordinates
transfer the derivative tests back to the physical Hamiltonian.
-/

@[expose] public section
noncomputable section

open Function Matrix Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi.Mobile

open Probability Memory.Ising

variable {I : Type*} [Fintype I] [DecidableEq I]
    {S : Mobile I} {x : I → ℝ} {i : I} {j : Fin S.m} {κ ρ β w r M s z : ℝ}

omit [DecidableEq I] in
theorem Active.card (ha : S.Active κ) (hκ : 0 < κ) : S.m ≤ Fintype.card I := by
  choose a ht hz using ha
  have hi : Injective a := by
    intro j k he
    by_contra h
    have hh := ht j
    rw [he,hz k j h,abs_zero] at hh
    exact hκ.not_ge hh
  simpa using Fintype.card_le_of_injective a hi

lemma potential_pivot (h : ∀ k, k ≠ j → S.gain i k = 0) (x : I → ℝ) (t : ℝ) :
    S.potential (update x i t) =
      update (S.potential x) j (S.potential x j + (t - x i) * S.gain i j) := by
  ext k
  by_cases he : k = j
  · subst k
    rw [update_self, S.potential_update]
  · rw [update_of_ne he, S.potential_update, h k he, mul_zero, add_zero]

/-- The scalar offset cancels from the change in an energy difference. -/
lemma fieldDerivative_pivot (h : ∀ k, k ≠ j → S.gain i k = 0)
    (hg : RegularLevels S.chain.spinLevels (S.potential x)) (a b : S.Config) :
    fieldDerivative (fun y => S.energy y a - S.energy y b) i x =
      fieldDerivative (fun u => S.chain.spinLevels u a - S.chain.spinLevels u b) j
        (S.potential x) * S.gain i j := by
  let u (t : ℝ) := S.potential x j + (t - x i) * S.gain i j
  have hu : HasDerivAt u (S.gain i j) (x i) := by
    simpa only [u, one_mul] using
      ((((hasDerivAt_id' (x i)).sub_const (x i)).mul_const (S.gain i j)).const_add
        (S.potential x j))
  let f (t : ℝ) := S.chain.spinLevels (update (S.potential x) j t) a -
    S.chain.spinLevels (update (S.potential x) j t) b
  have hf : HasDerivAt f (deriv f (S.potential x j)) (u (x i)) := by
    rw [show u (x i) = S.potential x j by simp [u]]
    exact ((hg a j).fun_sub (hg b j)).hasDerivAt
  have he : (fun t => S.energy (update x i t) a - S.energy (update x i t) b) = f ∘ u := by
    ext t
    simp only [energy, add_sub_add_right_eq_sub, potential_pivot h]
    rfl
  rw [fieldDerivative, he, (hf.comp (x i) hu).deriv]
  rfl

theorem regular_of_simple (hs : Injective (S.energy x)) : RegularLevels S.energy x := by
  intro a i
  obtain ⟨p,hp⟩ := (S.spectrum x).state a
  exact (S.block.derivative hs i p hp).differentiableAt

theorem pair_subset (ha : S.Active κ) (hκ : 0 < κ) (hw : 0 ≤ w)
    (h : PairTest S.energy w (κ * r) x) :
    PairTest S.chain.spinLevels w r (S.potential x) := by
  by_contra hg
  have hs : Injective (S.energy x) := by
    intro a b he
    exact injective_of_good hg hw (add_right_cancel he)
  have hr := regularLevels_of_good hg
  obtain ⟨a,b,hab,hh⟩ := h.resolve_left (not_not.mpr (regular_of_simple hs))
  refine hg (Or.inr ⟨a,b,hab,hh.imp ?_ ?_⟩)
  · simp only [energy, add_sub_add_right_eq_sub, imp_self]
  · intro hd j
    obtain ⟨i,hi,hp⟩ := ha j
    have h' := hd i
    rw [fieldDerivative_pivot hp hr, abs_mul, mul_comm] at h'
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans h') hκ

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

theorem potential_law (ha : S.Active κ) (hκ : 0 < κ)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β)) (hρ : 0 ≤ ρ) (hb : 0 ≤ β)
    (j : Fin S.m) : ConditionalBound (μ.map S.potential) j (powerLaw (ρ / κ ^ β) β) := by
  obtain ⟨i,hi,hp⟩ := ha j
  refine (hμ i).projection hρ hb hκ S.potential_continuous.measurable ?_ ?_
  · intro x t
    rw [potential_pivot hp, eraseField, update_idem]
    rfl
  · intro x s t
    rw [S.potential_update, S.potential_update,
      show S.potential x j + (s - x i) * S.gain i j -
        (S.potential x j + (t - x i) * S.gain i j) = S.gain i j * (s - t) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

/-- A single sector with unconstrained field shifts. The cutoff event
concerns the mobile potentials and hopping entries only. -/
theorem pair_scaled_on (ha : S.Active κ) (hκ : 0 < κ)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hz : 0 < z) :
    μ {x | Bounded (S.chain.sample (S.potential x)) M ∧
      PairTest S.energy (z ^ (1 + β + 2*s)) (κ * z ^ (1 + β + s)) x} ≤
      powerLaw (spinBase M (ρ / κ ^ β) β s ^ S.m) (s * β) z := by
  have hF : AEMeasurable S.potential μ := S.potential_continuous.measurable.aemeasurable
  have : IsProbabilityMeasure (μ.map S.potential) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr (by infer_instance)
  have hh := spin_pair_scaled_on S.chain
    (potential_law ha hκ hμ hρ (hs.le.trans hsβ.le)) (by positivity) hs hsβ hβ hM hz
  refine (measure_mono ?_).trans ((Measure.le_map_apply hF _).trans hh)
  rintro x ⟨hb,ht⟩
  exact ⟨hb,pair_subset ha hκ (by positivity) ht⟩

theorem pair_scaled (ha : S.Active κ) (hκ : 0 < κ)
    (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hsβ : s < β) (hβ : β ≤ 1) (hM : 1 ≤ M)
    (hbound : ∀ᵐ x ∂μ, Bounded (S.chain.sample (S.potential x)) M)
    (hz : 0 < z) :
    μ {x | PairTest S.energy (z ^ (1 + β + 2*s)) (κ * z ^ (1 + β + s)) x} ≤
      powerLaw (spinBase M (ρ / κ ^ β) β s ^ S.m) (s * β) z := by
  refine (measure_mono_ae ?_).trans (pair_scaled_on ha hκ hμ hρ hs hsβ hβ hM hz)
  exact hbound.mono fun _ hx hh => ⟨hx,hh⟩

end Mbl.Jacobi.Mobile
