import Kpz.ThermalTransport.Spectrum
import Kpz.ThermalCurrent.Cut

/-!
# From typical momentum fibres to every momentum

At positive temperature the static current mass can depend on momentum.
Continuity is therefore stated directly for finite measures. Continuous
frequency cutoffs allow the two arc bounds to be extended in opposite
directions, without any assumption about atoms on the boundary.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Kpz.ThermalCurrent

/-- A representation of the current measure by time evolution on one fibre. -/
structure Realization (μ : Measure ℝ) where
  H : Type
  [space : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  V : ℝ → H →L[ℂ] H
  P : Set ℝ → H →L[ℂ] H
  x : H
  group : Inputs.UGroup V
  spectral : Inputs.SpecRes V P
  measure : spectral.sm x = μ

attribute [instance] Realization.space Realization.innerSpace Realization.complete

/-- Weak continuity of an unnormalized family of finite measures. -/
def Weak (I : ℝ → Measure ℝ) : Prop :=
  ∀ f : BoundedContinuousFunction ℝ ℝ, Continuous fun k => ∫ ω, f ω ∂I k

variable {X : ThermalTransport.Spectrum}

theorem continuous_between (hc : Weak X.I) {u v : ℝ} (huv : u < v) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ k, X.currentMass k u ≤ g k ∧ g k ≤ X.currentMass k v := by
  have hd : Disjoint (Ioo (-v) v)ᶜ (Icc (-u) u) := by
    exact disjoint_left.mpr fun _ hx hy =>
      hx ⟨lt_of_lt_of_le (neg_lt_neg huv) hy.1, lt_of_le_of_lt hy.2 huv⟩
  obtain ⟨f,hout,hin,hf⟩ := exists_bounded_zero_one_of_closed
    isOpen_Ioo.isClosed_compl isClosed_Icc hd
  refine ⟨_, hc f, fun k => ?_⟩
  have eq (w : ℝ) : X.currentMass k w =
      ∫ z, (Icc (-w) w).indicator (fun _ => (1:ℝ)) z ∂X.I k := by
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
    rfl
  rw [eq u, eq v]
  constructor
  · refine integral_mono ((integrable_const _).indicator measurableSet_Icc)
      (f.integrable _) (fun z => ?_)
    by_cases h : z ∈ Icc (-u) u
    · rw [indicator_of_mem h, hin h]
      exact le_rfl
    rw [indicator_of_notMem h]
    exact (hf z).1
  · refine integral_mono (f.integrable _) ((integrable_const _).indicator measurableSet_Icc)
      (fun z => ?_)
    by_cases h : z ∈ Icc (-v) v
    · rw [indicator_of_mem h]
      exact (hf z).2
    rw [indicator_of_notMem h, hout (fun hz => h (Ioo_subset_Icc_self hz))]
    exact le_rfl

theorem extend_upper (hc : Weak X.I) {u v A : ℝ} (huv : u < v)
    (hb : ∀ᵐ k, X.currentMass k v ≤ A) (k : ℝ) : X.currentMass k u ≤ A := by
  obtain ⟨g,hg,hs⟩ := continuous_between hc huv
  have hdense : Dense {k | g k ≤ A} :=
    Measure.dense_of_ae (μ := volume) (hb.mono fun j hj => (hs j).2.trans hj)
  exact (hs k).1.trans (closure_minimal (Subset.refl _) (isClosed_le hg continuous_const)
    (hdense k))

theorem extend_lower (hc : Weak X.I) {u v A r : ℝ} (huv : u < v)
    (hb : ∀ᵐ k, |k| < r → A ≤ X.currentMass k u) {k : ℝ} (hk : |k| < r) :
    A ≤ X.currentMass k v := by
  obtain ⟨g,hg,hs⟩ := continuous_between hc huv
  have hdense : Dense {j : ℝ | |j| < r → A ≤ g j} :=
    Measure.dense_of_ae (μ := volume) (hb.mono fun j hj h => (hj h).trans (hs j).1)
  have closed : IsClosed {j : ℝ | |j| < r → A ≤ g j} := by
    simp only [imp_iff_not_or, not_lt, ofPred_or]
    exact (isClosed_le continuous_const continuous_abs).union (isClosed_le continuous_const hg)
  have h := closure_minimal (Subset.refl _) closed (hdense k)
  exact (h hk).trans (hs k).2

end Kpz.ThermalCurrent
