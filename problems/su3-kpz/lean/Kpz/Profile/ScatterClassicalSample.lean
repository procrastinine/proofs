import Kpz.Profile.ScatterSampling
import Kpz.Profile.ScatterMeasurable

/-!
# Classical scattering on marked samples

A finite sample chooses the two signed lists, ranks, widths and
rapidities. Conditioning on its size and its discrete data reduces
measurability of the scattering cost to the fixed-list theorem.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {X : Type*} {d : ℕ} [NeZero d]

def classicalSample (A S : Set X) (height : X → ℕ) (label : X → RowLabel)
    (q : Matrix (Fin d) (Fin d) ℂ) (s : Sample X) : ℝ :=
  planeCost (sampleMarks height s) q (positiveList A S s) (negativeList A S s) (sampleMarks label s)

variable {A S : Set X} {height : X → ℕ} {label : X → RowLabel}
  {q : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma classicalSample_nonneg (s : Sample X) : 0 ≤ classicalSample A S height label q s :=
  planeCost_nonneg _ _ _ _ _

lemma classicalSample_size (s : Sample X) (hC : probeWeight q ^ 2 / 2 ≤ C)
    (hw : ∀ i : Fin s.1, (label (s.2 i.val)).r ≤ 1) :
    |classicalSample A S height label q s| ≤ C * (1 + (s.1 : ℝ)) ^ 2 := by
  apply (planeCost_size (sampleMarks height s) q (positiveList A S s) (negativeList A S s)
    (s := sampleMarks label s) hw).trans
  have h : (((positiveList A S s).length + (negativeList A S s).length : ℕ) : ℝ) ≤
      1 + (s.1 : ℝ) := by
    have g : (((positiveList A S s).length + (negativeList A S s).length : ℕ) : ℝ) ≤ s.1 :=
      by exact_mod_cast signedLists_size A S s
    linarith
  rw [mul_pow, mul_comm, mul_div_right_comm]
  have h₀ : 0 ≤ C := le_trans (by positivity) hC
  gcongr

variable [MeasurableSpace X]

lemma measurable_classicalSample (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hh : Measurable height) (hv : Measurable fun x => (label x).v)
    (hr : Measurable fun x => (label x).r) (q : Matrix (Fin d) (Fin d) ℂ) :
    Measurable (classicalSample A S height label q) := by
  refine measurable_from_prod_countable_right fun m => ?_
  let D := (Fin m → ℕ) × (Fin m → Bool) × (Fin m → Bool)
  let data (x : ℕ → X) : D :=
    (sampleMarks height (m, x), selection A S (m, x), selection A Sᶜ (m, x))
  let J (p : D × (ℕ → X)) :=
    planeCost p.1.1 q ((List.finRange m).filter p.1.2.1) ((List.finRange m).filter p.1.2.2)
      (sampleMarks label (m, p.2))
  have hd : Measurable data := (measurable_sampleMarks hh m).prodMk
    ((measurable_selection hA hS m).prodMk (measurable_selection hA hS.compl m))
  have hj : Measurable J := by
    refine measurable_from_prod_countable_right fun z => ?_
    exact measurable_planeCost (s := fun x : ℕ → X => (sampleMarks label (m, x) : Fin m → RowLabel))
      z.1 q ((List.finRange m).filter z.2.1) ((List.finRange m).filter z.2.2)
      (fun i => hv.comp (measurable_pi_apply i.val))
      (fun i => hr.comp (measurable_pi_apply i.val))
  exact hj.comp (hd.prodMk measurable_id)

end Kpz.Profile.Scatter
