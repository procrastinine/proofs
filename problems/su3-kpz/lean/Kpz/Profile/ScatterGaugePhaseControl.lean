import Kpz.Profile.ScatterGaugeDyadicBand
import Kpz.Profile.ScatterGaugeOffset

/-!
# Cut estimates for sums of real phases

The norm is taken after passing to unit complex numbers, so the
calculus below never requires a choice of argument or a bound on a
lifted phase. The cost of a finite sum is at most its cardinality
times the sum of the costs.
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

variable {α : Type} [Fintype α] {A B D : ℝ} {f g h : ℝ × Ω → ℝ}

def signalPhase (f : ℝ × Ω → ℝ) (w : ℝ × Ω) := Angle.unit (f w)

lemma unit_abel (x : ℝ) : Angle.unit x = Abel.phase (-x) := by
  rw [Abel.phase_exp,Complex.ofReal_neg,neg_neg,Angle.unit]

lemma signal_unimodular (hf : Measurable f) : Unimodular (signalPhase f) :=
  ⟨by unfold signalPhase Angle.unit;fun_prop,fun _ => Angle.norm_unit _⟩

abbrev phaseDensity (f g : ℝ × Ω → ℝ) := cutDensity (signalPhase f) (signalPhase g)

structure PhaseEstimate (κ : Kernel ℝ Ω) (N : ℝ) (f g : ℝ × Ω → ℝ) (A : ℝ) : Prop where
  first : Measurable f
  second : Measurable g
  integrable : Integrable (phaseDensity f g) (brillouin ⊗ₘ κ)
  bound : cutVariance N κ (signalPhase f) (signalPhase g) ≤ A

namespace PhaseEstimate

lemma nonneg (h : PhaseEstimate κ N f g A) : 0 ≤ A :=
  le_trans (div_nonneg (integral_nonneg (cutDensity_nonneg _ _)) (sq_nonneg _)) h.bound

lemma mono (h : PhaseEstimate κ N f g A) (hle : A ≤ B) : PhaseEstimate κ N f g B :=
  ⟨h.first,h.second,h.integrable,h.bound.trans hle⟩

lemma reflexive (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (N : ℝ) (hf : Measurable f) :
    PhaseEstimate κ N f f 0 :=
  ⟨hf,hf,by simp [phaseDensity,show cutDensity (signalPhase f) (signalPhase f) = 0 from funext fun p => by simp [cutDensity]],by simp [cutVariance,cutDensity]⟩

lemma symm (h : PhaseEstimate κ N f g A) : PhaseEstimate κ N g f A := by
  have he : phaseDensity g f = phaseDensity f g :=
    funext fun _ => by rw [phaseDensity,phaseDensity,cutDensity,cutDensity,norm_sub_rev]
  refine ⟨h.second,h.first,he.symm ▸ h.integrable,?_⟩
  unfold cutVariance
  rw [show cutDensity (signalPhase g) (signalPhase f) = _ from he]
  exact h.bound

lemma trans (h₁ : PhaseEstimate κ N f g A) (h₂ : PhaseEstimate κ N g h B) :
    PhaseEstimate κ N f h (2*(A+B)) := by
  obtain ⟨hi,hb⟩ := JointRows.cut_triangle (signal_unimodular h₁.first).measurable
    (signal_unimodular h₂.second).measurable h₁.symm.integrable h₂.integrable N
  exact ⟨h₁.first,h₂.second,hi,hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add h₁.symm.bound h₂.bound) (by norm_num))⟩

lemma sum_density (F G : α → ℝ × Ω → ℝ) (w : ℝ × Ω) :
    phaseDensity (fun w => ∑ i, F i w) (fun w => ∑ i, G i w) w ≤
      Fintype.card α * ∑ i, phaseDensity (F i) (G i) w := by
  let d := fun i => ‖Angle.unit (F i w)-Angle.unit (G i w)‖
  have hb (s : Finset α) :
      ‖Angle.unit (∑ i ∈ s, F i w) - Angle.unit (∑ i ∈ s, G i w)‖ ≤ ∑ i ∈ s, d i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,Angle.unit_add,
        Angle.unit_add]
      exact (Abel.multiply_error (Angle.norm_unit _) (Angle.norm_unit _)).trans
        (add_le_add le_rfl ih)
  have hs : (∑ i, d i)^2 ≤ Fintype.card α * ∑ i, d i^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) d
  unfold phaseDensity cutDensity signalPhase
  rw [←Finset.sum_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (hb _) _).trans hs)
    (sq_nonneg _)

lemma sum {F G : α → ℝ × Ω → ℝ} {E : α → ℝ} (h : ∀ i, PhaseEstimate κ N (F i) (G i) (E i)) :
    PhaseEstimate κ N (fun w => ∑ i, F i w) (fun w => ∑ i, G i w) (Fintype.card α*∑ i, E i) := by
  have hf := Finset.measurable_fun_sum Finset.univ (fun i _ => (h i).first)
  have hg := Finset.measurable_fun_sum Finset.univ (fun i _ => (h i).second)
  have hi := (integrable_finsetSum Finset.univ (fun i _ => (h i).integrable)).const_mul
    (Fintype.card α:ℝ)
  have hx := hi.mono' (cutDensity_measurable (signal_unimodular hf).measurable
    (signal_unimodular hg).measurable).aestronglyMeasurable
    (.of_forall fun w => (Real.norm_of_nonneg (cutDensity_nonneg _ _ w)).trans_le (sum_density F G w))
  refine ⟨hf,hg,hx,?_⟩
  unfold cutVariance
  refine (div_le_div_of_nonneg_right (integral_mono hx hi (sum_density F G)) (sq_nonneg _)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ fun i _ => (h i).integrable,
    mul_div_assoc,Finset.sum_div]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).bound) (by positivity)

end PhaseEstimate
end Kpz.Profile.Gauge
