import Kpz.Profile.ScatterGaugePhaseControl

/-!
# Limits in the cut variance

Several parameters can vary in different orders. The formulation
uses an arbitrary filter so a finite product or a triangle inequality
can be taken before specializing to the physical order of limits.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N C x t k K : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]

variable {α : Type} [Fintype α] {β : Type*} {l : Filter β} {M : β → ℝ}
  {f g h : β → ℝ × Ω → ℝ}

def PhaseLimit (κ : Kernel ℝ Ω) (l : Filter β) (M : β → ℝ)
    (f g : β → ℝ × Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ b in l, PhaseEstimate κ (M b) (f b) (g b) δ

namespace PhaseLimit

lemma symm (h : PhaseLimit κ l M f g) : PhaseLimit κ l M g f :=
  fun _ hδ => (h _ hδ).mono fun _ he => he.symm

lemma trans (h₁ : PhaseLimit κ l M f g) (h₂ : PhaseLimit κ l M g h) :
    PhaseLimit κ l M f h := by
  intro δ hδ
  filter_upwards [h₁ (δ/4) (by positivity),h₂ (δ/4) (by positivity)] with b h₁ h₂
  exact (h₁.trans h₂).mono (by linarith)

lemma congr {F G : β → ℝ × Ω → ℝ} (h : PhaseLimit κ l M f g)
    (hf : ∀ᶠ b in l, f b = F b) (hg : ∀ᶠ b in l, g b = G b) : PhaseLimit κ l M F G := by
  intro δ hδ
  filter_upwards [h _ hδ,hf,hg] with b hb h₁ h₂
  rwa [←h₁,←h₂]

lemma sum {F G : α → β → ℝ × Ω → ℝ} (h : ∀ i, PhaseLimit κ l M (F i) (G i)) :
    PhaseLimit κ l M (fun b w => ∑ i, F i b w) (fun b w => ∑ i, G i b w) := by
  intro δ hδ
  let c := (Fintype.card α:ℝ)
  let t := δ/(1+c^2)
  have ht : 0 < t := by unfold t;positivity
  have hh : ∀ᶠ b in l, ∀ i, PhaseEstimate κ (M b) (F i b) (G i b) t :=
    eventually_all.mpr fun i => h i t ht
  filter_upwards [hh] with b hb
  apply (PhaseEstimate.sum hb).mono
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change c*(c*t) ≤ δ
  rw [←mul_assoc,←sq,show t=δ/(1+c^2) from rfl,←mul_div_assoc,
    div_le_iff₀ (by positivity)]
  nlinarith

lemma of_bound {A : β → ℝ} (ha : Tendsto A l (𝓝 0))
    (h : ∀ᶠ b in l, PhaseEstimate κ (M b) (f b) (g b) (A b)) :
    PhaseLimit κ l M f g := by
  intro δ hδ
  filter_upwards [ha.eventually (gt_mem_nhds hδ),h] with b hb he
  exact he.mono (le_of_lt hb)

lemma of_zones {A : ℝ → β → ℝ}
    (ha : ∀ T : ℝ, 0 < T → Tendsto (A T) l (𝓝 0))
    (h : ∀ T : ℝ, 0 < T →
      ∀ᶠ b in l, PhaseEstimate κ (M b) (f b) (g b) (2*A T b*T+16/T)) :
    PhaseLimit κ l M f g := by
  intro δ hδ
  let T := 32/δ
  have ht : 0 < T := by unfold T; positivity
  have hb : 16/T = δ/2 := by unfold T;field_simp;norm_num
  filter_upwards [h T ht,(ha T ht).eventually (gt_mem_nhds (show 0 < δ/(4*T) by positivity))]
    with b he hx
  have hy : A T b < δ/(4*T) := hx
  rw [lt_div_iff₀ (by positivity)] at hy
  exact he.mono (by linarith)

end PhaseLimit
end Kpz.Profile.Gauge
