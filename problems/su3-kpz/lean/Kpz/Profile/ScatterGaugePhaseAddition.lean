import Kpz.Profile.ScatterGaugePhaseLimit

/-!
# Adding phase approximations

Multiplication by a common unitary leaves the cut distance unchanged.
A triangle inequality then combines errors for two separately
approximated phases, even when they are dependent.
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

variable {α : Type*} {l : Filter α} {M : α → ℝ} {A B : ℝ} {f g h : ℝ × Ω → ℝ}

lemma PhaseEstimate.shift (hf : PhaseEstimate κ N f g A) (hh : Measurable h) :
    PhaseEstimate κ N (fun w => f w+h w) (fun w => g w+h w) A := by
  have he :
      phaseDensity (fun w => f w+h w) (fun w => g w+h w) = phaseDensity f g := by
    funext w
    simp only [phaseDensity,cutDensity,signalPhase,Angle.unit_add,
      ←sub_mul,norm_mul,Angle.norm_unit,mul_one]
  refine ⟨hf.first.add hh,hf.second.add hh,he.symm ▸ hf.integrable,?_⟩
  change (∫ w, phaseDensity (fun w => f w+h w) (fun w => g w+h w) w ∂brillouin ⊗ₘ κ)/N^2 ≤ A
  rw [he]
  exact hf.bound

lemma PhaseEstimate.add {f' g' : ℝ × Ω → ℝ}
    (hf : PhaseEstimate κ N f g A) (hg : PhaseEstimate κ N f' g' B) :
    PhaseEstimate κ N (fun w => f w+f' w) (fun w => g w+g' w) (2*(A+B)) := by
  refine (hf.shift hg.first).trans ?_
  simpa only [add_comm] using hg.shift hf.second

lemma PhaseLimit.add {f g f' g' : α → ℝ × Ω → ℝ}
    (hf : PhaseLimit κ l M f g) (hg : PhaseLimit κ l M f' g') :
    PhaseLimit κ l M (fun a w => f a w+f' a w) (fun a w => g a w+g' a w) := by
  intro δ hδ
  filter_upwards [hf (δ/4) (by positivity),hg (δ/4) (by positivity)] with a ha hb
  exact (ha.add hb).mono (by linarith)

end Kpz.Profile.Gauge
