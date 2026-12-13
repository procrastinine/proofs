import Kpz.Profile.ScatterInvariant

/-!
# An adjacent exchange in the presence of spectator registers

The state is a family of projections indexed by labels. Only two
coordinates change during an exchange. Acting by the same unitary on
these coordinates and fixing all other coordinates gives the group
action used to prove preservation of the independent product law.
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq α]
  (s : α → RowLabel) (i j : α) (hne : (s i).v ≠ (s j).v)

/-- Exchange just the labels `i` and `j`. -/
def step (p : α → Plane d) (k : α) : Plane d :=
  if k = i then (exchangePair (s i) (s j) hne (p i, p j)).1
  else if k = j then (exchangePair (s i) (s j) hne (p i, p j)).2
  else p k

lemma step_left (p : α → Plane d) :
    step s i j hne p i = (exchangePair (s i) (s j) hne (p i, p j)).1 := by simp [step]

lemma step_right (p : α → Plane d) :
    step s i j hne p j = (exchangePair (s i) (s j) hne (p i, p j)).2 := by
  have hji : j ≠ i := fun e => hne (by rw [e])
  simp [step, hji]

lemma step_other (p : α → Plane d) {k : α} (hi : k ≠ i) (hj : k ≠ j) :
    step s i j hne p k = p k := by simp [step, hi, hj]

lemma continuous_step : Continuous (step (d := d) s i j hne) := by
  apply continuous_pi
  intro k
  have hi : Continuous fun p : α → Plane d => p i := continuous_apply i
  have hj : Continuous fun p : α → Plane d => p j := continuous_apply j
  have hc := (continuous_exchangePair (d := d) (s i) (s j) hne).comp (hi.prodMk hj)
  by_cases hki : k = i
  · subst k
    simp_rw [step_left]
    exact hc.fst
  by_cases hkj : k = j
  · subst k
    simp_rw [step_right]
    exact hc.snd
  simp_rw [step_other s i j hne _ hki hkj]
  exact continuous_apply _

lemma step_product (p : α → Plane d) (z : ℂ) :
    (s j).factor (step s i j hne p j).val z * (s i).factor (step s i j hne p i).val z =
      (s i).factor (p i).val z * (s j).factor (p j).val z := by
  rw [step_left, step_right]
  exact exchange_product (s i) (s j) hne (p i).property (p j).property z

/-- Simultaneous rotation of the exchanged pair, with the other planes
unchanged. -/
def pairRotation (i j : α) (u : unitaryGroup d ℂ) (p : α → Plane d) (k : α) : Plane d :=
  if k = i ∨ k = j then rotatePlane u (p k) else p k

lemma pairRotation_mul (u v : unitaryGroup d ℂ) (p : α → Plane d) :
    pairRotation i j (u * v) p = pairRotation i j u (pairRotation i j v p) := by
  funext k
  unfold pairRotation
  split_ifs
  · exact rotatePlane_mul u v (p k)
  · rfl

lemma continuous_pairRotation :
    Continuous (Function.uncurry (pairRotation (d := d) i j)) := by
  refine continuous_pi fun k => ?_
  have h : Continuous fun p : unitaryGroup d ℂ × (α → Plane d) => p.2 k :=
    (continuous_apply k).comp continuous_snd
  change Continuous fun p : unitaryGroup d ℂ × (α → Plane d) =>
    if k = i ∨ k = j then rotatePlane p.1 (p.2 k) else p.2 k
  by_cases hk : k = i ∨ k = j
  · simp only [hk, ite_true]
    let F := Function.uncurry (rotatePlane (d := d))
    let g (p : unitaryGroup d ℂ × (α → Plane d)) := (p.1, p.2 k)
    have hg : Continuous g := continuous_fst.prodMk h
    have hf : Continuous F := continuous_rotatePlane
    change Continuous (F ∘ g)
    exact hf.comp hg
  · simp only [hk, ite_false]
    exact h

lemma step_orbit (p : α → Plane d) :
    ∃ u : unitaryGroup d ℂ, step s i j hne p = pairRotation i j u p := by
  obtain ⟨U, hU, he⟩ := exchange_orbit (s i) (s j) hne (p i).property (p j).property
  let u : unitaryGroup d ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩
  refine ⟨u, ?_⟩
  funext k
  by_cases hki : k = i
  · subst k
    rw [step_left]
    simp only [pairRotation, true_or, ite_true]
    apply Subtype.ext
    exact congrArg Prod.fst he
  by_cases hkj : k = j
  · subst k
    rw [step_right]
    simp only [pairRotation, or_true, ite_true]
    apply Subtype.ext
    exact congrArg Prod.snd he
  simp [step, pairRotation, hki, hkj]

lemma step_trace (p : α → Plane d) (k : α) :
    trace (step s i j hne p k).val = trace (p k).val := by
  obtain ⟨u, hu⟩ := step_orbit s i j hne p
  rw [hu, pairRotation]
  split
  · exact rotate_trace (UnitaryGroup.star_mul_self u) _
  · rfl

lemma step_equivariant (u : unitaryGroup d ℂ) (p : α → Plane d) :
    step s i j hne (pairRotation i j u p) = pairRotation i j u (step s i j hne p) := by
  have he := exchange_equivariant (s i) (s j) (UnitaryGroup.star_mul_self u)
    (p i).val (p j).val
  funext k
  by_cases hki : k = i
  · subst k
    simp only [step_left, pairRotation, true_or, or_true, ite_true]
    apply Subtype.ext
    exact congrArg Prod.fst he
  by_cases hkj : k = j
  · subst k
    simp only [step_right, pairRotation, true_or, or_true, ite_true]
    apply Subtype.ext
    exact congrArg Prod.snd he
  simp [step, pairRotation, hki, hkj]

variable [Fintype α] (ν : α → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]

/-- Independent plane laws with arbitrary rank at each label. -/
def Invariant : Prop := ∀ k u, MeasurePreserving (rotatePlane u) (ν k) (ν k)

lemma pairRotation_preserving (hν : Invariant ν) (u : unitaryGroup d ℂ) :
    MeasurePreserving (pairRotation i j u) (Measure.pi ν) (Measure.pi ν) := by
  let f (k : α) (P : Plane d) := if k = i ∨ k = j then rotatePlane u P else P
  have hf (k : α) : MeasurePreserving (f k) (ν k) (ν k) := by
    by_cases hk : k = i ∨ k = j
    · simpa only [f, hk, ite_true] using hν k u
    · simp only [f, hk, ite_false]
      exact MeasurePreserving.id (ν k)
  exact measurePreserving_pi ν ν (f := f) hf

theorem step_preserving (hν : Invariant ν) :
    MeasurePreserving (step s i j hne) (Measure.pi ν) (Measure.pi ν) := by
  let _ : CompactSpace (unitaryGroup d ℂ) := compact_unitary
  let _ : BorelSpace (α → Plane d) := Pi.borelSpace (ι := α) (X := fun _ => Plane d)
  exact equivariant_preserving (act := pairRotation i j) (T := step s i j hne)
    (continuous_pairRotation i j) (pairRotation_mul i j) (pairRotation_preserving i j ν hν)
    (continuous_step s i j hne) (step_equivariant s i j hne) (step_orbit s i j hne)

end Kpz.Profile.Scatter
