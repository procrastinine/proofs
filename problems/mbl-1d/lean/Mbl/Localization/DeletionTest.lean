module

public import Mbl.Localization.Residual
public import Mbl.Probability.Concentration

/-!
# Testing a concentrated mode against a deleted spectrum

A mode with substantial weight at the center responds to changing its
field. The spectrum of the matrix with that site deleted is fixed under
this change. A divided difference bounds the set of field values at
which even an approximate mode can approach one of those levels. This
argument does not require simple eigenvalues or a continuous branch.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset MeasureTheory Function
open scoped ENNReal

open Mbl.Probability Mbl.Jacobi

variable {I : Type*} [DecidableEq I] {S : Finset I} {i : I}
    {A B : Matrix I I ℝ} {x : I → ℝ} {z δ : ℝ}

/-- Some restricted vector with a large center has small residual at z. -/
def CenterTest (A : Matrix I I ℝ) (S : Finset I) (i : I) (x : I → ℝ) (z δ : ℝ) : Prop :=
  ∃ u : I → ℝ, 1 / 2 ≤ |u i| ∧ (∑ k ∈ S, |u k| ≤ 2) ∧ Approximate A S x z u δ

/-- At a fixed energy all successful center fields lie in an interval
of length at most sixteen times the residual tolerance. -/
theorem center_diameter (ha : A.IsHermitian) (hi : i ∈ S) (hδ : 0 ≤ δ)
    {s t : ℝ} (h : CenterTest A S i (update x i s) z δ)
    (h' : CenterTest A S i (update x i t) z δ) : s - t ≤ 16 * δ := by
  obtain ⟨u, hu, hu', he⟩ := h
  obtain ⟨v, hv, hv', he'⟩ := h'
  have hb := he.compare ha hδ he' hu' hv'
  rw [Finset.sum_eq_single_of_mem i hi, update_self, update_self, add_sub_cancel_right,
    abs_mul, abs_mul] at hb
  · have hm : 1 / 4 ≤ |u i| * |v i| := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (s - t)), le_abs_self (s - t)]
  · intro k _ hk
    simp [update_of_ne hk]

variable [Fintype I]

/-- The test succeeds at one of the levels after deleting the center. -/
def NearMinor (A : Matrix I I ℝ) (S : Finset I) (i : I) (δ : ℝ) (x : I → ℝ) : Prop :=
  ∃ z, principal A (S.erase i) x z = 0 ∧ CenterTest A S i x z δ

theorem NearMinor.transfer (h : NearMinor A S i δ x) (he : SameOn S A B) :
    NearMinor B S i δ x := by
  obtain ⟨z, hz, u, hu, hu', ha⟩ := h
  have hr : SameOn (S.erase i) A B := fun k hk l hl =>
    he k (Finset.mem_erase.mp hk).2 l (Finset.mem_erase.mp hl).2
  exact ⟨z, (hr.principal_eq x z) ▸ hz, u, hu, hu', ha.transfer he⟩

theorem continuous_principal (A : Matrix I I ℝ) (S : Finset I) :
    Continuous (fun q : (I → ℝ) × ℝ => principal A S q.1 q.2) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro k l
  by_cases hk : k ∈ S
  · simp only [activeRows, Matrix.of_apply, hk, ite_true]
    by_cases he : k = l <;> simp [Matrix.scalar_apply, he] <;> fun_prop
  · simp only [activeRows, Matrix.of_apply, hk, ite_false]
    exact continuous_const

private theorem closed_all {X J : Type*} [TopologicalSpace X] {P : X → J → Prop}
    (h : ∀ j, IsClosed {x | P x j}) : IsClosed {x | ∀ j, P x j} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem measurable_nearMinor (A : Matrix I I ℝ) (S : Finset I) (i : I) (δ : ℝ) :
    MeasurableSet {x | NearMinor A S i δ x} := by
  let E : Set ((I → ℝ) × ℝ × (I → ℝ)) :=
    {q | principal A (S.erase i) q.1 q.2.1 = 0 ∧ 1 / 2 ≤ |q.2.2 i| ∧
      (∑ k ∈ S, |q.2.2 k| ≤ 2) ∧ ∀ k : S, |residual A S q.1 q.2.1 q.2.2 k| ≤ δ}
  have hp : Continuous fun q : (I → ℝ) × ℝ × (I → ℝ) => principal A (S.erase i) q.1 q.2.1 := by
    have hc : Continuous fun q : (I → ℝ) × ℝ × (I → ℝ) => (q.1, q.2.1) := by fun_prop
    simpa only [Function.comp_def] using (continuous_principal A (S.erase i)).comp hc
  have he : IsClosed E := by
    refine IsClosed.and (isClosed_eq hp continuous_const)
      (IsClosed.and (isClosed_le continuous_const ?_)
        (IsClosed.and (isClosed_le ?_ continuous_const)
          (closed_all fun k => isClosed_le ?_ continuous_const)))
    · fun_prop
    · fun_prop
    · unfold residual
      fun_prop
  have hm : {x | NearMinor A S i δ x} = Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨z, hz, u, hu, hu', hr⟩
      exact ⟨(x, z, u), ⟨hz, hu, hu', fun k => hr k k.prop⟩, rfl⟩
    · rintro ⟨⟨x, z, u⟩, ⟨hz, hu, hu', hr⟩, rfl⟩
      exact ⟨z, hz, u, hu, hu', fun k hk => hr ⟨k, hk⟩⟩
  have hs := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset he (Set.subset_univ E))
  obtain ⟨K, hK, hu⟩ := hs
  rw [hm, ← hu]
  exact MeasurableSet.iUnion fun m => (hK m).measurableSet

/-- The roots of a principal determinant can be covered by at most as
many real points as there are sites. -/
theorem principal_roots (A : Matrix I I ℝ) (S : Finset I) (x : I → ℝ) :
    ∃ F : Finset ℝ, F.card ≤ S.card ∧ ∀ z, principal A S x z = 0 → z ∈ F := by
  let H := (A + diagonal x).submatrix (fun i : S => i.val) (fun i : S => i.val)
  refine ⟨H.charpoly.roots.toFinset,
    H.charpoly.roots.toFinset_card_le.trans (H.charpoly.card_roots'.trans ?_), fun z hz => ?_⟩
  · simp
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots H.charpoly_monic.ne_zero,
      Polynomial.IsRoot.def]
    exact (principal_eq A S x z).symm.trans hz

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

/-- A single conditional concentration bound gives a polynomial volume
cost for the comparison, with exponent one in the number of sites. -/
theorem nearMinor_measure (ha : A.IsHermitian) (hi : i ∈ S) (hμ : ConditionalBound μ i q)
    (hδ : 0 ≤ δ) : μ {x | NearMinor A S i δ x} ≤ (S.erase i).card * q (16 * δ) := by
  apply hμ.section_bound (measurable_nearMinor _ _ _ _)
  intro x ν hν
  obtain ⟨F, hc, hf⟩ := principal_roots A (S.erase i) x
  let E := fun z => {s | CenterTest A S i (update x i s) z δ}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le F E).trans ?_)
  · rintro s ⟨z, hz, ht⟩
    rw [principal_update (Finset.notMem_erase _ _)] at hz
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hf z hz, ht⟩⟩
  · have hb (z : ℝ) : ν (E z) ≤ q (16 * δ) :=
      hν.of_diameter (by positivity) fun _ hs _ ht => center_diameter ha hi hδ hs ht
    refine (Finset.sum_le_sum fun z _ => hb z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr hc) _

end Mbl.Localization
