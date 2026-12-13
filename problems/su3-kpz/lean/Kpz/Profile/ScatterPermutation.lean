import Kpz.Profile.ScatterFactors
import Kpz.Profile.ScatterStep

/-!
# Refactorization in any order

Every permutation of labels with distinct rapidities admits a continuous
refactorization of the product. The output is unique and each plane keeps
its rank. Under independent rotation-invariant input laws the output has
exactly the same independent laws.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {s : α → RowLabel} {L R W : List α}

/-- The product is preserved and the registers outside the list are fixed. -/
structure Reorders (s : α → RowLabel) (L R : List α) (T : (α → Plane d) → α → Plane d) : Prop where
  perm : L.Perm R
  fixed : ∀ p i, i ∉ L → T p i = p i
  factors : ∀ p z, product s R (T p) z = product s L p z

namespace Reorders

variable {T V : (α → Plane d) → α → Plane d}

lemma unique (hs : Separated s L) (hT : Reorders s L R T) (hV : Reorders s L R V) : T = V := by
  funext p i
  by_cases hi : i ∈ L
  · refine product_unique s (hs.perm hT.perm) ?_ i (hT.perm.mem_iff.mp hi)
    intro j _
    rw [hT.factors, hV.factors]
  · rw [hT.fixed p i hi, hV.fixed p i hi]

lemma identity (s : α → RowLabel) (L : List α) : Reorders (d := d) s L L id :=
  ⟨List.Perm.refl _, fun _ _ _ => rfl, fun _ _ => rfl⟩

lemma comp (hV : Reorders s R W V) (hT : Reorders s L R T) : Reorders s L W (V ∘ T) := by
  refine ⟨hT.perm.trans hV.perm, ?_, ?_⟩
  · intro p i hi
    exact (hV.fixed (T p) i (fun h => hi (hT.perm.mem_iff.mpr h))).trans (hT.fixed p i hi)
  · intro p z
    exact (hV.factors (T p) z).trans (hT.factors p z)

lemma cons (i : α) (hi : i ∉ L) (hT : Reorders s L R T) :
    Reorders s (i :: L) (i :: R) T := by
  refine ⟨hT.perm.cons i, fun p j hj => hT.fixed p j (fun h => hj (List.mem_cons_of_mem i h)), ?_⟩
  intro p z
  rw [product_cons, product_cons, hT.fixed p i hi, hT.factors]

lemma swap [DecidableEq α] {i j : α} (hs : Separated s (i :: j :: L))
    (hne : (s i).v ≠ (s j).v) :
    Reorders (d := d) s (i :: j :: L) (j :: i :: L) (step s i j hne) := by
  refine ⟨List.Perm.swap _ _ _, ?_, ?_⟩
  · intro p k h
    simp only [List.mem_cons, not_or] at h
    exact step_other s i j hne p h.1 h.2.1
  · intro p z
    have he : product s L (step s i j hne p) z = product s L p z := by
      apply product_congr
      intro k hk
      exact step_other s i j hne p
        (fun e => hs.cons.1 k (List.mem_cons_of_mem j hk) (by rw [e]))
        (fun e => hs.cons.2.cons.1 k hk (by rw [e]))
    simp only [product_cons, he]
    rw [← Matrix.mul_assoc, step_product, Matrix.mul_assoc]

end Reorders

variable [Fintype α] [DecidableEq α] (ν : α → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]

/-- An arbitrary permutation is handled by composing adjacent exchanges.
The preceding uniqueness theorem makes the output independent of the
decomposition of the permutation. -/
theorem permute_exists (hν : Invariant ν) (hp : L.Perm R) (hs : Separated s L) :
    ∃ T : (α → Plane d) → α → Plane d, Reorders s L R T ∧ Continuous T ∧
      MeasurePreserving T (Measure.pi ν) (Measure.pi ν) ∧
      ∀ p i, trace (T p i).val = trace (p i).val := by
  induction hp with
  | nil =>
    exact ⟨id, Reorders.identity _ _, continuous_id, MeasurePreserving.id _, fun _ _ => rfl⟩
  | @cons i L R h ih =>
    have hi : i ∉ L := fun hmem => hs.cons.1 i hmem rfl
    obtain ⟨T, ht, hc, hm, he⟩ := ih hs.cons.2
    exact ⟨T, ht.cons i hi, hc, hm, he⟩
  | swap j i L =>
    have hne := hs.cons.1 j (by simp)
    exact ⟨step s i j hne, Reorders.swap hs hne, continuous_step s i j hne,
      step_preserving s i j hne ν hν, step_trace s i j hne⟩
  | trans h₁ _ ih₁ ih₂ =>
    obtain ⟨T, ht, hc, hm, he⟩ := ih₁ hs
    obtain ⟨V, hv, hc', hm', he'⟩ := ih₂ (hs.perm h₁)
    exact ⟨V ∘ T, hv.comp ht, hc'.comp hc, hm'.comp hm,
      fun p i => (he' (T p) i).trans (he p i)⟩

/-- Existence, uniqueness, continuity, rank and law preservation. -/
theorem permute (hν : Invariant ν) (hp : L.Perm R) (hs : Separated s L) :
    ∃! T : (α → Plane d) → α → Plane d, Reorders s L R T ∧ Continuous T ∧
      MeasurePreserving T (Measure.pi ν) (Measure.pi ν) ∧
      ∀ p i, trace (T p i).val = trace (p i).val := by
  obtain ⟨T, hT⟩ := permute_exists ν hν hp hs
  exact ⟨T, hT, fun V hV => hV.1.unique hs hT.1⟩

end Kpz.Profile.Scatter
