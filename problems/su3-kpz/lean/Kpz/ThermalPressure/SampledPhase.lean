import Kpz.ThermalPressure.JointList
import Kpz.Profile.WaveSamplingLaw
import Kpz.Profile.WaveExponent

/-!
# Sampled rows and the exponent of their average

A signed mark selects a phase or its conjugate. For marks distributed
according to the coefficients of a band approximation, the mean number of
marks times the mean of the selected phase is a pair of integrals over all
rows: the imaginary part gives a phase, and one minus the real part a loss.
Averaging the squared distance of two sampled vectors gives the spectral
integral of the resulting damped cosine.
-/

noncomputable section

open Real Filter MeasureTheory ProbabilityTheory Kpz.Profile Kpz.Profile.Cut
open Kpz.ThermalPressure.Kernel Kpz.ThermalState.Fusion Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Cell
open scoped Topology NNReal ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure
open ThermalTransport

namespace RowSum

variable {d : ℕ} {Ω : Type*} (G : RowIndex d → Ω → ℂ → ℂ)

/-- The phase selected by a signed row. -/
def signed (w : Ω) (i : RowIndex d × Bool) (u : ℝ) : ℂ :=
  if i.2 then G i.1 w u else conj (G i.1 w u)

/-- One minus the real part of a phase. -/
def lossAt (w : Ω) (z : RowIndex d × ℝ) : ℝ := 1 - (G z.1 w z.2).re

variable {Y : Type*}

open Classical in
/-- The phase selected by a mark, equal to one for an omitted mark. -/
def field (A : Set Y) (i : Y → RowIndex d × Bool) (v : Y → ℝ) (w : Ω) (y : Y) : ℂ :=
  if y ∈ A then signed G w (i y) (v y) else 1

variable {G} (hu : ∀ i w (u : ℝ), ‖G i w u‖ = 1)

include hu in
lemma signed_unit (w : Ω) (i : RowIndex d × Bool) (u : ℝ) : ‖signed G w i u‖ = 1 := by
  unfold signed
  split
  · exact hu _ _ _
  · rw [Complex.norm_conj]; exact hu _ _ _

include hu in
lemma field_unit (A : Set Y) (i : Y → RowIndex d × Bool) (v : Y → ℝ) (w : Ω) (y : Y) :
    ‖field G A i v w y‖ = 1 := by
  unfold field
  split
  · exact signed_unit hu _ _ _
  · exact norm_one

include hu in
lemma lossAt_bounds (w : Ω) (z : RowIndex d × ℝ) : 0 ≤ lossAt G w z ∧ lossAt G w z ≤ 2 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (G z.1 w z.2)).trans_eq (hu _ _ _))
  unfold lossAt
  constructor <;> linarith [h.1,h.2]

include hu in
lemma angle_unit (w : Ω) (z : RowIndex d × ℝ) : |angle G w z| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (hu _ _ _)

variable [MeasurableSpace Ω] [MeasurableSpace Y]
  (hm : Measurable fun z : Ω × (RowIndex d × ℝ) => G z.2.1 z.1 z.2.2)

include hm in
lemma signed_measurable :
    Measurable fun z : Ω × ((RowIndex d × Bool) × ℝ) => signed G z.1 z.2.1 z.2.2 := by
  have h₁ : Measurable fun z : Ω × ((RowIndex d × Bool) × ℝ) => G z.2.1.1 z.1 z.2.2 :=
    hm.comp (measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp
      measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  have h₂ : MeasurableSet {z : Ω × ((RowIndex d × Bool) × ℝ) | z.2.1.2 = true} :=
    (measurable_snd.comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton true)
  exact Measurable.ite h₂ h₁ (Complex.continuous_conj.measurable.comp h₁)

include hm in
lemma field_measurable {A : Set Y} {i : Y → RowIndex d × Bool} {v : Y → ℝ}
    (ha : MeasurableSet A) (hi : Measurable i) (hv : Measurable v) :
    Measurable (Function.uncurry (field G A i v)) := by
  classical
  exact Measurable.ite (measurable_snd ha)
    ((signed_measurable hm).comp (measurable_fst.prodMk ((hi.prodMk hv).comp measurable_snd)))
    measurable_const

include hm in
lemma phase_measurable : Measurable (Function.uncurry (angle G)) :=
  Complex.measurable_im.comp hm

include hm in
lemma lossAt_measurable : Measurable (Function.uncurry (lossAt G)) :=
  measurable_const.sub (Complex.measurable_re.comp hm)

variable {A : Set Y} {i : Y → RowIndex d × Bool} {v : Y → ℝ}
  {r : ℝ≥0} {ν : Measure Y} [IsProbabilityMeasure ν]

include hu hm in
/-- The exponent of the average over the marks. -/
theorem sampled_exponent (ha : MeasurableSet A) (hi : Measurable i) (hv : Measurable v)
    {b : RowIndex d → ℝ → ℝ} (hb : Integrable (fun z => b z.1 z.2) (rowMeasure d))
    (hs : SamplesRows b volume fun f => (r:ℝ) * ∫ z, A.indicator (fun y => f (i y) (v y)) z ∂ν)
    (w : Ω) :
    poissonPhase r ν (field G A i v w) =
        Cut.weighted (rowMeasure d) (fun z => b z.1 z.2) (angle G) w ∧
      poissonLoss r ν (field G A i v w) =
        Cut.weighted (rowMeasure d) (fun z => |b z.1 z.2|) (lossAt G) w := by
  have hsm : Measurable fun z : (RowIndex d × Bool) × ℝ => signed G w z.1 z.2 :=
    (signed_measurable hm).comp ((measurable_const (a := w)).prodMk measurable_id)
  have hfm : Measurable (field G A i v w) :=
    (field_measurable hm ha hi hv).comp measurable_prodMk_left
  have hfi : Integrable (field G A i v w) ν :=
    (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable
      (.of_forall fun _ => (field_unit hu _ _ _ _ _).le)
  have him : (∫ y, (field G A i v w y).im ∂ν) = (∫ y, field G A i v w y ∂ν).im := integral_im hfi
  have hre : (∫ y, (field G A i v w y).re ∂ν) = (∫ y, field G A i v w y ∂ν).re := integral_re hfi
  constructor
  · have hg : Integrable (fun z => b z.1 z.2 * angle G w z) (rowMeasure d) :=
      integrable_weighted_at hb (fun _ => (phase_measurable hm).comp measurable_prodMk_left)
        (angle_unit hu) w
    have hf := hs (fun j u => (signed G w j u).im) (Complex.measurable_im.comp hsm)
      ⟨1,fun j u => (Complex.abs_im_le_norm _).trans_eq (signed_unit hu w j u)⟩
    rw [poissonPhase,← him,Cut.weighted,row_integral hg]
    have h₁ : (r:ℝ) * ∫ y, (field G A i v w y).im ∂ν =
        (r:ℝ) * ∫ z, A.indicator (fun y => (signed G w (i y) (v y)).im) z ∂ν := by
      congr 1
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases hy : y ∈ A <;> simp [field,hy]
    rw [h₁]
    refine hf.2.tsum_eq.symm.trans (tsum_congr fun j =>
      integral_congr_ae (.of_forall fun u => ?_))
    by_cases h : 0 ≤ b j u
    · simp [signedTest,signed,angle,h,abs_of_nonneg h]
    · simp [signedTest,signed,angle,h,abs_of_neg (lt_of_not_ge h)]
  · have hg : Integrable (fun z => |b z.1 z.2| * lossAt G w z) (rowMeasure d) :=
      integrable_weighted_at (g := lossAt G) hb.abs
        (fun _ => (lossAt_measurable hm).comp measurable_prodMk_left) (A := 2) (fun w z => by
          rw [abs_of_nonneg (lossAt_bounds hu w z).1]; exact (lossAt_bounds hu w z).2) w
    have hf := hs (fun j u => 1 - (signed G w j u).re)
      (measurable_const.sub (Complex.measurable_re.comp hsm))
      ⟨2,fun j u => by
        have h := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (signed_unit hu w j u))
        rw [abs_le]; constructor <;> linarith [h.1,h.2]⟩
    rw [poissonLoss,← hre,Cut.weighted,row_integral hg]
    have h₁ : (r:ℝ) * (1 - ∫ y, (field G A i v w y).re ∂ν) =
        (r:ℝ) * ∫ z, A.indicator (fun y => 1 - (signed G w (i y) (v y)).re) z ∂ν := by
      congr 1
      have hfr : Integrable (fun y => (field G A i v w y).re) ν := hfi.re
      have h₂ : 1 - ∫ y, (field G A i v w y).re ∂ν = ∫ y, (1 - (field G A i v w y).re) ∂ν := by
        rw [integral_sub (integrable_const 1) hfr]
        simp
      rw [h₂]
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases hy : y ∈ A <;> simp [field,hy]
    rw [h₁]
    refine hf.2.tsum_eq.symm.trans (tsum_congr fun j =>
      integral_congr_ae (.of_forall fun u => ?_))
    by_cases h : 0 ≤ b j u <;> simp [signedTest,signed,lossAt,h]

end RowSum

section Lists
variable {Y : Type*} [MeasurableSpace Y] {A P : Set Y} {s : Sample Y}

private lemma filter_prod {α : Type*} (p q : α → Bool) (f g h : α → ℂ)
    (hh : ∀ j, (if p j then f j else 1) * (if q j then g j else 1) = h j) (L : List α) :
    ((L.filter p).map f).prod * ((L.filter q).map g).prod = (L.map h).prod := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons,List.prod_cons,← ih,← hh j,List.filter_cons,List.filter_cons]
    split <;> split <;> simp <;> ring

omit [MeasurableSpace Y] in
/-- The product over a sample is the product over the first list and the conjugate product over
the second. -/
lemma sampled_lists {d : ℕ} {Ω : Type*} {G : RowIndex d → Ω → ℂ → ℂ}
    {i : Y → RowIndex d × Bool} {v : Y → ℝ} (hi : ∀ y ∈ A, (i y).2 = true ↔ y ∈ P) (w : Ω) :
    sampleProduct (RowSum.field G A i v w) s =
      ((positiveList A P s).map fun j => G (i (s.2 j.val)).1 w (v (s.2 j.val))).prod *
      ((negativeList A P s).map fun j => conj (G (i (s.2 j.val)).1 w (v (s.2 j.val)))).prod := by
  rw [negativeList,positiveList,positiveList,filter_prod _ _ _ _
    (fun j : Fin s.1 => RowSum.field G A i v w (s.2 j.val)),← Fin.prod_univ_def,sampleProduct,
    Finset.prod_range]
  intro j
  by_cases h₁ : s.2 j.val ∈ A
  · have := hi _ h₁
    by_cases h₂ : s.2 j.val ∈ P
    · simp [selection,RowSum.field,RowSum.signed,h₁,h₂,this]
    · simp [selection,RowSum.field,RowSum.signed,h₁,h₂,this]
  · simp [selection,RowSum.field,h₁]

end Lists

end Kpz.ThermalPressure
