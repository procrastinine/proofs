module

public import Mbl.LateTime.Independent
public import Mbl.Nonresonance.TraceRelations

/-!
# Independent phases after deleting levels

If every integer relation is constant within each sector, then every
selection omitting at least one level in each nonempty sector has
independent uniform phases in the long-time average. Measurements of
the selected phases need no scalar symmetry.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Finset

namespace Mbl.LateTime

variable {ι κ α : Type*} [Fintype ι] (s : ι → κ) (E : ι → ℝ)

open Nonresonance

omit [Fintype ι] in
def phasePath (E : ι → ℝ) : C(ℝ × UnitAddTorus ι, UnitAddTorus ι) :=
  ⟨fun z => phases E z.1, (phases_continuous E).comp continuous_fst⟩

lemma phasePath_observation (f : C(UnitAddTorus ι, ℂ)) (t : ℝ) :
    observation (haar ι) (phasePath E) f t = f (phases E t) := by
  change (∫ _ : UnitAddTorus ι, f (phases E t) ∂haar ι) = _
  rw [integral_const, probReal_univ, one_smul]

theorem free_phases (h : ∀ c : ι → ℤ, frequency E c = 0 → c = 0)
    {f : UnitAddTorus ι → ℂ} (hf : Continuous f) :
    HasMean (fun t => f (phases E t)) (∫ x, f x ∂haar ι) := by
  classical
  let Q : C(ℝ × UnitAddTorus ι, UnitAddTorus ι) := ⟨Prod.snd, continuous_snd⟩
  have hc (c) : HasMean (fun t => observation (haar ι) (phasePath E) (mFourier c) t -
      observation (haar ι) Q (mFourier c) t) 0 := by
    simp_rw [phasePath_observation, character_phases]
    have he : -frequency E c = 0 ↔ c = 0 :=
      ⟨fun hc => h c (neg_eq_zero.mp hc), fun hc => by simp [hc, frequency]⟩
    have hh := (phase_mean (-frequency E c)).sub (HasMean.const (∫ x, mFourier c x ∂haar ι))
    rw [if_congr he rfl rfl, ← character_haar, sub_self] at hh
    exact hh
  have hh := same_average (haar ι) (phasePath E) (haar ι) Q hc ⟨f,hf⟩
  simp_rw [phasePath_observation] at hh
  change HasMean (fun t => f (phases E t) - ∫ x, f x ∂haar ι) 0 at hh
  simpa only [sub_add_cancel, zero_add] using! hh.add (HasMean.const (∫ x, f x ∂haar ι))

variable [Fintype α] (p : α ↪ ι)

lemma deleted_independent (h : TraceRelations s E)
    (hp : ∀ i, ∃ j, s i = s j ∧ j ∉ Set.range p) :
    ∀ c : α → ℤ, frequency (E ∘ p) c = 0 → c = 0 := by
  intro c hc
  let d : ι → ℤ := Function.extend p c 0
  have hon (i) : d (p i) = c i := p.injective.extend_apply c 0 i
  have hoff (i) (hi : i ∉ Set.range p) : d i = 0 := Function.extend_apply' (f := p) c (0 : ι → ℤ) i hi
  have hd : (∑ i, (d i : ℝ) * E i) = 0 := by
    rw [← Fintype.sum_of_injective p p.injective (fun i => (c i : ℝ) * E (p i))
      (fun i => (d i : ℝ) * E i) (fun i hi => by simp [hoff i hi])
      (fun i => by rw [hon])]
    exact hc
  ext i
  obtain ⟨j,hj,hj'⟩ := hp (p i)
  rw [← hon, h d hd _ j hj, hoff j hj', Pi.zero_apply]

theorem deleted_phases (h : TraceRelations s E)
    (hp : ∀ k, ∃ i, s i = k ∧ i ∉ Set.range p)
    {f : UnitAddTorus α → ℂ} (hf : Continuous f) :
    HasMean (fun t => f (phases (E ∘ p) t)) (∫ x, f x ∂haar α) :=
  free_phases _ (deleted_independent s E p h fun i => by
    obtain ⟨j,hj,hj'⟩ := hp (s i)
    exact ⟨j,hj.symm,hj'⟩) hf

theorem deleted_real_phases (h : TraceRelations s E)
    (hp : ∀ k, ∃ i, s i = k ∧ i ∉ Set.range p)
    {f : UnitAddTorus α → ℝ} (hf : Continuous f) :
    HasMean (fun t => f (phases (E ∘ p) t)) (∫ x, f x ∂haar α) := by
  have hh := (deleted_phases s E p h hp (Complex.continuous_ofReal.comp hf)).map Complex.reCLM
  simpa only [Function.comp_apply, Complex.reCLM_apply, integral_complex_ofReal, Complex.ofReal_re]
    using! hh

end Mbl.LateTime
