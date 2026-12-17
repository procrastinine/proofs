import Kpz.ThermalPressure.RowRecovery

/-!
# The signed thermal band as a scalar random variable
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

open ThermalHierarchy
variable {site : RowIndex d} {c : Flows}

def angle (F : RowIndex d → Ω → ℂ → ℂ) (w : Ω) (a : RowIndex d × ℝ) :=
  (F a.1 w a.2).im

def band (F : RowIndex d → Ω → ℂ → ℂ) (P W : Family d) (r : ℕ) (C : Cutoff) (M : ℝ) :=
  Cut.weighted (rowMeasure d) (bandDensity P W r C M) (angle F)

def deviation (F : RowIndex d → Ω → ℂ → ℂ) (site : RowIndex d) (c : Flows)
    (P W : Family d) (r : ℕ) (C : Cutoff) (M : ℝ) (w : Ω) :=
  frequency (F site) c r w - band F P W r C M w

omit [IsFiniteMeasure μ] in
lemma angle_measurable (h : ∀ i, RegularRow μ (F i)) :
    Measurable (Function.uncurry (angle F)) := by
  let a := fun p : RowIndex d × Ω × ℝ => (F p.1 p.2.1 p.2.2).im
  have ha : Measurable a := by
    apply measurable_from_prod_countable_right
    intro i
    exact ((h i).measurable.comp (measurable_fst.prodMk measurable_snd.complex_ofReal)).im
  exact ha.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

omit [IsFiniteMeasure μ] in
lemma angle_bound (h : ∀ i, RegularRow μ (F i)) (w : Ω) (a : RowIndex d × ℝ) :
    |angle F w a| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (real_unit ((h a.1).path w) _)

lemma band_integrable (h : ∀ i, RegularRow μ (F i)) (hl : WeightLaw P W r J)
    (C : Cutoff) (hm : 2 ≤ M) :
    Integrable (band F P W r C M) μ := by
  obtain ⟨D,hD,hd⟩ := hl.envelope C
  exact (weighted_mean ((hd M hm).1.mass hm hD.le).1 (angle_measurable h) (angle_bound h)).1

lemma band_pair (h : ∀ i, RegularRow μ (F i)) (hl : WeightLaw P W r J)
    (Z : Jet.Test Ω) (C : Cutoff) (hm : 2 ≤ M) :
    (∫ w, Z.z w * band F P W r C M w ∂μ) = boundaryTest μ Z F P W r C M := by
  let a := fun w x => Z.z w * angle F w x
  have ha : Measurable (Function.uncurry a) :=
    (Z.measurable.comp measurable_fst).mul (angle_measurable h)
  have hb (w x) : |a w x| ≤ 1 := by
    rw [show a w x = Z.z w * angle F w x from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Z.bound _)).trans (angle_bound h w x)
  have he (w) : Z.z w * band F P W r C M w =
      Cut.weighted (rowMeasure d) (bandDensity P W r C M) a w := by
    rw [band,Cut.weighted,Cut.weighted,←integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold a
    ring
  simp_rw [he]
  obtain ⟨D,hD,hd⟩ := hl.envelope C
  obtain ⟨_,hw,ht⟩ := weighted_mean (μ:=μ) ((hd M hm).1.mass hm hD.le).1 ha hb
  rw [hw,row_integral ht]
  refine (row_sum (f:=fun i => ∫ x, edgeTerm μ Z F P W r C M i x) (by linarith) ?_).tsum_eq
  intro i hi
  have hu (x : ℝ) : bandDensity P W r C M (i,x) = 0 := by
    rw [bandDensity,bandWeight_zero _ _ _ _ (by linarith) hi,Complex.zero_re]
  simp only [edgeTerm,hu,zero_mul,integral_zero]

lemma deviation_integrable (h : ∀ i, RegularRow μ (F i)) (hl : WeightLaw P W r J)
    (C : Cutoff) (hm : 2 ≤ M) (site : RowIndex d) (c : Flows) :
    Integrable (deviation F site c P W r C M) μ :=
  (((h site).lift.observed ⟨fun _ => 1,measurable_const,fun _ => by norm_num⟩ c r).1).sub
    (band_integrable h hl C hm)

lemma deviation_pair (h : ∀ i, RegularRow μ (F i)) (hl : WeightLaw P W r J)
    (Z : Jet.Test Ω) (C : Cutoff) (hm : 2 ≤ M) (site : RowIndex d) (c : Flows) :
    (∫ w, Z.z w * deviation F site c P W r C M w ∂μ) =
      (∫ w, Z.z w * frequency (F site) c r w ∂μ) - boundaryTest μ Z F P W r C M := by
  have hi : Integrable (frequency (F site) c r) μ := ((h site).lift.observed Z c r).1
  simp_rw [deviation,mul_sub]
  rw [integral_sub (Z.integrable hi) (Z.integrable (band_integrable h hl C hm)),band_pair h hl Z C hm]

end RowSum

end Kpz.ThermalPressure
