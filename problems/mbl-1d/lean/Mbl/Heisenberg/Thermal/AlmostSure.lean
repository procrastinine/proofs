module

public import Mbl.Heisenberg.Thermal.Analytic
public import Mbl.Heisenberg.Thermal.UniformField
public import Mbl.Heisenberg.Thermal.Trace
public import Mbl.Heisenberg.Locality.Average
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Topology

/-!
# Nonzero local response almost surely

Prescribing finitely many fields gives a nonzero response for every
allowed exterior. We release the prescribed fields one at a time.
Analyticity in each released coordinate implies that a zero occurs only
on a null set for its continuous distribution. Independence lets us
repeat this step under the original product law.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset NormedSpace Filter MeasureTheory Function
open scoped Matrix.Norms.L2Operator Topology

variable {W β : ℝ}

lemma continuous_gibbs (Λ : Finset ℤ) (W β : ℝ) (A : Op Λ) :
    Continuous (fun ω => (gibbs (H Λ W ω) β A).re) := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have ht := (Matrix.traceLinearMap (Config Λ) ℝ ℂ).toContinuousLinearMap.continuous
  have he := NormedSpace.exp_continuous.comp
    ((continuous_const (y := -β)).smul (continuous_H Λ W))
  exact Complex.continuous_re.comp ((ht.comp (he.mul continuous_const)).div
    (ht.comp he) (fun ω => partition_ne (H_selfAdjoint _ _ _) _))

lemma continuous_totalResponse (Λ : Finset ℤ) (W β : ℝ) :
    Continuous (fun ω => totalResponse Λ W ω β) := by
  simp only [totalResponse,response_expand]
  exact (continuous_gibbs _ _ _ _).sub
    ((continuous_gibbs _ _ _ _).mul (continuous_gibbs _ _ _ _))

theorem susceptibility_measurable (W β : ℝ) :
    Measurable (fun ω => susceptibility W ω β) := by
  exact (StronglyMeasurable.limUnder (l := atTop)
    (fun n => (continuous_totalResponse (box n) W β).stronglyMeasurable)).measurable

private def pin (S : Finset ℤ) (x : ℝ) (ω : ℤ → ℝ) (i : ℤ) :=
  if i ∈ S then x else ω i

private lemma pin_measurable (S : Finset ℤ) (x : ℝ) : Measurable (pin S x) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ S
  · simp only [pin,ite_eq_left h]
    exact measurable_const
  · simp only [pin,ite_eq_right h]
    exact measurable_pi_apply _

private lemma pin_update {S : Finset ℤ} {i : ℤ} (hi : i ∉ S) (x t : ℝ) (ω : ℤ → ℝ) :
    pin S x (update ω i t) = update (pin S x ω) i t := by
  funext j
  by_cases hj : j = i
  · simp [pin,hj,hi]
  simp [pin,update_of_ne hj]

private lemma pin_insert (S : Finset ℤ) (i : ℤ) (x : ℝ) (ω : ℤ → ℝ) :
    pin (insert i S) x ω = update (pin S x ω) i x := by
  funext j
  by_cases hj : j = i
  · simp [pin,hj]
  simp [pin,hj]

private lemma release_field {f : (ℤ → ℝ) → ℝ} (hf : Measurable f) (i : ℤ)
    (h : ∀ᵐ ω ∂disorder, ∀ᵐ t ∂singleField, f (update ω i t) ≠ 0) :
    ∀ᵐ ω ∂disorder, f ω ≠ 0 := by
  have hm : MeasurePreserving (fun p : (ℤ → ℝ) × ℝ => update p.1 i p.2)
      (disorder.prod singleField) disorder :=
    update_preserving (fun _ : ℤ => singleField) i
  have hs : MeasurableSet {ω | f ω ≠ 0} :=
    (measurableSet_singleton (0:ℝ)).compl.preimage hf
  rw [← hm.map_eq,ae_map_iff hm.measurable.aemeasurable hs]
  exact (Measure.ae_prod_iff_ae_ae (p := fun p => f (update p.1 i p.2) ≠ 0)
    (hs.preimage hm.measurable)).mpr h

lemma analytic_nonzero_ae {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {x : ℝ} (hx : f x ≠ 0) : ∀ᵐ t ∂singleField, f t ≠ 0 := by
  have he := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left (fun h => hx (h (Set.mem_univ x)))
  have : NullSingletonClass singleField := by
    refine ⟨fun t => ?_⟩
    simp [singleField]
  have hh := he.filter_mono (ae_restrict_le_codiscreteWithin
    (μ := singleField) MeasurableSet.univ)
  rwa [Measure.restrict_univ] at hh

private lemma release_all (x : ℝ) (S : Finset ℤ)
    (h : ∀ᵐ ω ∂disorder, susceptibility W (pin S x ω) β ≠ 0) :
    ∀ᵐ ω ∂disorder, susceptibility W ω β ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have he : pin ∅ x = id := by ext; simp [pin]
    rwa [he] at h
  | @insert i S hi ih =>
    refine ih (release_field
      ((susceptibility_measurable W β).comp (pin_measurable S x)) i ?_)
    filter_upwards [fields_bounded,h] with ω hω hn
    have hB : 0 ≤ max 1 |x| := zero_le_one.trans (le_max_left _ _)
    have hp (j : ℤ) : |pin S x ω j| ≤ max 1 |x| := by
      unfold pin
      split
      · exact le_max_right _ _
      · exact (hω j).trans (le_max_left _ _)
    rw [pin_insert] at hn
    have h₁ := analytic_nonzero_ae (susceptibility_analytic W β hB hp i) hn
    exact h₁.mono fun t ht => by simpa only [Function.comp_apply,pin_update hi] using ht

theorem susceptibility_ne_ae (hW : W ≠ 0) (hb : β ≠ 0) :
    ∀ᵐ ω ∂disorder, susceptibility W ω β ≠ 0 := by
  obtain ⟨x,S,h⟩ := nonzero_on_box hW hb
  refine release_all x S ?_
  filter_upwards [fields_bounded] with ω hω
  exact h (pin S x ω) (fun i hi => by simp [pin,hi])
    (fun i hi => by simpa only [pin,ite_eq_right hi] using hω i)

/-- For each fixed inverse temperature the overlap needed for the
thermal time-average estimate holds with probability one. -/
theorem cutOverlap_ae (hW : W ≠ 0) (β : ℝ) :
    ∀ᵐ ω ∂disorder, CutOverlap W ω β := by
  by_cases hb : β = 0
  · subst β
    exact Eventually.of_forall (overlap_zero W)
  filter_upwards [fields_bounded,susceptibility_ne_ae hW hb] with _ hω hs
  exact overlap_of_susceptibility zero_le_one hω hs

end Mbl.Heisenberg.Thermal
