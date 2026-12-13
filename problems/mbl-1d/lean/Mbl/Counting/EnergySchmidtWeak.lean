module

public import Mbl.Counting.EnergySchmidtBox
public import Mbl.Counting.QuasimodeWeak

/-!
# What escape of energy transfer implies for arbitrary quasimodes

For any fixed positive Schmidt threshold and density there is a
positive residual tolerance, independent of the volume, below which
no such family exists in sufficiently large volumes. The same holds
for bases with a positive mean weight, even if only the mean residual
is controlled. The time at which escape is tested is fixed before
passing to large volumes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

open MeasureTheory Filter
open scoped Topology

variable {V : Type*} {l : Filter V} {b : ℝ} {X : V → Box b}

/-- Uniform smallness over all orthonormal families and all choices
of energy centers. A single residual tolerance works for both a
fixed fraction of the spectrum and a mean over the whole spectrum. -/
def SchmidtDecay (X : V → Box b) (l : Filter V) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ β : ℝ, 0 < β → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ j in l, ∀ η : ℝ, η ≤ δ →
      ¬ (Many (X j).H a β η ∨ LargeMean (X j).H a η)

/-- Escape of energy transfer rules out a nonvanishing Schmidt
weight at sufficiently fine, fixed energy resolution. -/
theorem decay_of_escape [l.IsCountablyGenerated] [l.NeBot]
    {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]
    (h : QuasimodeBox.Weak (fun j => (X j).toQuasimodeBox) l ν)
    (hs : Escape.SlidesOut ν) : SchmidtDecay X l := by
  intro a ha β hβ
  have h₁ := h.small_eventually hs (4*(1+b)/√a) (show 0 < β*a^2/128 by positivity)
  have h₂ := h.small_eventually hs (16*(1+b)/a) (show 0 < a^2/8 by positivity)
  obtain ⟨T,ht,hm,hl⟩ := ((eventually_gt_atTop (0:ℝ)).and (h₁.and h₂)).exists
  refine ⟨min 1 (a/2/T),by positivity,?_⟩
  filter_upwards [hm,hl] with j hj hj' η he
  obtain ⟨hη,hw⟩ := le_min_iff.mp he
  have ht' := (le_div_iff₀ ht).mp hw
  rintro (hf | hf)
  · exact hj.not_ge ((X j).many_lower ht ha hη ht' hf)
  · exact hj'.not_ge ((X j).largeMean_lower ht ha hη (ht'.trans (half_le_self ha.le)) hf)

namespace SchmidtDecay

variable (h : SchmidtDecay X l)
include h

theorem excludes {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {η : V → ℝ} (hη : Tendsto η l (𝓝 0)) :
    ∀ᶠ j in l, ¬ (Many (X j).H a β (η j) ∨ LargeMean (X j).H a (η j)) := by
  obtain ⟨δ,hδ,hf⟩ := h a ha β hβ
  filter_upwards [hf,hη.eventually_lt_const hδ] with j hj hj'
  exact hj _ hj'.le

/-- For any volume-dependent bases with vanishing mean residual,
the mean largest squared Schmidt coefficient tends to zero. -/
theorem mean_tendsto
    (U : ∀ j, Matrix ((X j).L × (X j).R) ((X j).L × (X j).R) ℂ)
    (E : ∀ j, (X j).L × (X j).R → ℝ)
    (hu : ∀ᶠ j in l, U j ∈ unitary (Matrix ((X j).L × (X j).R) ((X j).L × (X j).R) ℂ))
    (he : Tendsto (fun j => meanResidual (X j).H (U j) (E j)) l (𝓝 0)) :
    Tendsto (fun j => meanWeight (U j)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · exact Eventually.of_forall fun j => ha.trans_le
      (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  filter_upwards [hu,h.excludes ha zero_lt_one he] with j hj hs
  exact lt_of_not_ge fun hn => hs (Or.inr ⟨U j,E j,hj,le_rfl,hn⟩)

/-- Uniformly sampling the selected columns from the full Hilbert
space gives a probability tending to zero. The remaining columns
may be completely unrelated to the Hamiltonian. -/
theorem fraction_tendsto {a : ℝ} (ha : 0 < a)
    {η : V → ℝ} (hη : Tendsto η l (𝓝 0))
    (U : ∀ j, Matrix ((X j).L × (X j).R) ((X j).L × (X j).R) ℂ)
    (E : ∀ j, (X j).L × (X j).R → ℝ) (S : ∀ j, Finset ((X j).L × (X j).R))
    (hu : ∀ᶠ j in l, U j ∈ unitary (Matrix ((X j).L × (X j).R) ((X j).L × (X j).R) ℂ))
    (he : ∀ᶠ j in l, ∀ k ∈ S j,
      size ((X j).H *ᵥ (U j).col k - (E j k : ℂ) • (U j).col k) ≤ η j)
    (hs : ∀ᶠ j in l, ∀ k ∈ S j, a ≤ ‖column (U j) k‖^2) :
    Tendsto (fun j => ((S j).card : ℝ) / (Fintype.card ((X j).L × (X j).R) : ℝ))
      l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun β hβ => ?_⟩
  · exact Eventually.of_forall fun j => hc.trans_le (by positivity)
  filter_upwards [hu,he,hs,h.excludes ha hβ hη] with j hj he' hs' hf
  exact lt_of_not_ge fun hn => hf (Or.inl ⟨U j,E j,S j,hj,hn,he',hs'⟩)

end SchmidtDecay

end Mbl.Counting.EnergySchmidt
