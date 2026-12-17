import Kpz.ThermalPressure.RowTest

/-!
# The three thermal weights tested against bounded phase products
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}
attribute [local irreducible] stripPhase

lemma bounded_test {f : ℝ → ℝ} (hf : Measurable f) (ha : 0 ≤ A)
    (hm : ∀ x, |f x| ≤ A) : LinearTest f A :=
  ⟨ha,hf,fun x => (hm x).trans
    (le_mul_of_one_le_right ha (le_add_of_nonneg_right (abs_nonneg x)))⟩

lemma test_of_entry (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Jet.Test Ω)
    {X : ℝ → Ω → ℂ} (hm : Measurable (Function.uncurry X))
    (hx : ∀ x w, ‖X x w‖ = 1) :
    LinearTest (fun x => entry μ Z (X x)) (μ.real Set.univ) := by
  refine bounded_test
    (((Z.measurable.comp measurable_snd).mul hm.im).stronglyMeasurable.integral_prod_right'.measurable)
    measureReal_nonneg ?_
  intro x
  have h : UnitPhase (X x) :=
    ⟨hm.comp (measurable_const.prodMk measurable_id),hx x⟩
  exact h.entry_bound Z

omit [IsFiniteMeasure μ] in
lemma real_input (h : RegularRow μ (F i)) :
    Measurable (fun a : ℝ × Ω => atReal F a.1 i a.2) :=
  h.measurable.comp (measurable_snd.prodMk measurable_fst.complex_ofReal)

lemma Window.pair_test (hw : Window μ F M R D T B) (Z : Jet.Test Ω)
    (i : RowIndex d) (S : Finset (RowIndex d)) :
    LinearTest (fun x => coupled μ Z (atReal F x i) (atReal F x) S) (μ.real Set.univ) := by
  unfold coupled
  refine test_of_entry μ Z ?_ ?_
  · apply Measurable.mul
    · exact (Complex.continuous_conj.measurable.comp (real_input (hw.regular i))).pow_const 2
    exact Finset.measurable_prod _ (fun j _ => real_input (hw.regular j))
  intro x w
  simp only [norm_mul,norm_pow,Complex.norm_conj,norm_prod,fun j => (hw.unit j x).norm w,
    Finset.prod_const_one,one_pow,one_mul]

lemma Window.signal_test (hw : Window μ F M R D T B) (Z : Jet.Test Ω)
    (i : RowIndex d) : LinearTest (fun x => signal μ Z F x i) (μ.real Set.univ) :=
  test_of_entry μ Z (X:=fun x => atReal F x i)
    (real_input (hw.regular i)) (fun x => (hw.unit i x).norm)

lemma main_linear (hw : WeightLaw P W r J) (i : RowIndex d) :
    Integrable (fun x => g W r i x * (1+|x|)) := by
  obtain ⟨_,_,hu⟩ := hw.normalized.1.linear_moment ((hw.smooth.jet _).smul _) (by omega)
  exact (hu i).1

lemma along_linear (hw : WeightLaw P W r J) (i : RowIndex d) :
    Integrable (fun x => h P W r i x * (1+|x|)) := by
  have hm : SmoothAxis ((1-P)*normalizedWeight W r) :=
    fun j u => (analyticAt_const.sub (hw.regular j u)).mul
      (((hw.smooth.jet _).smul _) j u)
  have hb : AxisBound 2 (4+r) ((1-P)*normalizedWeight W r) := by
    rw [normalizedWeight,mul_smul_comm]
    exact hw.weighted.1.smul _
  obtain ⟨_,_,hu⟩ := hb.linear_moment hm (by omega)
  exact (hu i).1

lemma across_linear (hw : WeightLaw P W r J) (i : RowIndex d) :
    Integrable (fun x => v P W r i x * (1+|x|)) := by
  refine ((main_linear hw i).sub (along_linear hw i)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply,←sub_mul,←weights_add P W r i x,add_sub_cancel_left]

lemma drift_linear (hw : WeightLaw P W r J) (i : RowIndex d) :
    Integrable (fun x => regularDrift P W r i x * (1+|x|)) := by
  obtain ⟨_,_,hu⟩ := hw.normalized.2.linear_moment
    (hw.regular.drift ((hw.smooth.jet _).smul _)) (by omega)
  exact (hu i).1

end RowSum

end Kpz.ThermalPressure
