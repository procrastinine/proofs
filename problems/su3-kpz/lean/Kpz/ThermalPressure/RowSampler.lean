import Kpz.ThermalPressure.JointSample

/-!
# Samples of rows for an arbitrary density

A signed integrable density on the rows and rapidities defines a Poisson law of lists of rows: a
mark is drawn from the normalized absolute value of the density, its sign is the sign of the
density, and the intensity is the total mass. The average over these lists is a damped cosine,
whose phase and loss are the integrals of the density.
-/

noncomputable section

open Real Filter MeasureTheory ProbabilityTheory Kpz.Profile Kpz.Profile.Cut
open Kpz.ThermalPressure.Kernel Kpz.ThermalState.Fusion Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Cell
open scoped Topology NNReal ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure
open ThermalTransport

namespace RowSum
variable {d : ℕ} {b : RowIndex d × ℝ → ℝ}

/-- The signed row of a mark. -/
def markRow (b : RowIndex d × ℝ → ℝ) (y : RowIndex d × ℝ) : RowIndex d × Bool :=
  (y.1,decide (0 ≤ b y))

lemma markRow_measurable (hb : Measurable b) : Measurable (markRow b) :=
  measurable_fst.prodMk (measurable_to_bool (by
    have : (fun y => decide (0 ≤ b y)) ⁻¹' {true} = {y | 0 ≤ b y} := by ext y; simp
    rw [this]
    exact measurableSet_le measurable_const hb))

/-- The marks at which the density does not vanish. -/
def marked (b : RowIndex d × ℝ → ℝ) : Set (RowIndex d × ℝ) := {y | b y ≠ 0}

/-- The marks with a nonnegative density. -/
def plus (b : RowIndex d × ℝ → ℝ) : Set (RowIndex d × ℝ) := {y | 0 ≤ b y}

lemma marked_measurable (hb : Measurable b) : MeasurableSet (marked b) :=
  (hb (measurableSet_singleton 0)).compl

lemma markRow_plus (y : RowIndex d × ℝ) : (markRow b y).2 = true ↔ y ∈ plus b := by
  simp [markRow,plus]

/-- The total mass of a density. -/
def intensity (b : RowIndex d × ℝ → ℝ) : ℝ≥0 :=
  ⟨∫ z, |b z| ∂rowMeasure d,integral_nonneg fun _ => abs_nonneg _⟩

lemma signedTest_eq (f : RowIndex d × Bool → ℝ → ℝ) (i : RowIndex d) (u : ℝ) :
    signedTest (fun i u => b (i,u)) f i u = |b (i,u)| * f (markRow b (i,u)) u := rfl

/-- The sum over the rows of the integrals of an integrable function. -/
lemma row_hasSum {g : RowIndex d × ℝ → ℝ} (hi : Integrable g (rowMeasure d)) :
    (∀ i, Integrable (fun u => g (i,u))) ∧
      HasSum (fun i => ∫ u, g (i,u)) (∫ z, g z ∂rowMeasure d) := by
  have hi' : Integrable g ((Measure.count : Measure (RowIndex d)).prod volume) := hi
  have h₁ := (integrable_prod_iff hi'.aestronglyMeasurable).mp hi'
  have h₂ : ∀ i, Integrable (fun u => g (i,u)) := Measure.ae_count_iff.mp h₁.1
  refine ⟨h₂,?_⟩
  have h₃ : Summable fun i => ∫ u, g (i,u) := by
    have h₄ := integrable_count_iff.mp hi'.integral_prod_left
    exact h₄.of_norm
  rw [row_integral hi]
  exact h₃.hasSum

/-- **Samples of a density.** Every integrable density is the mean measure of a Poisson law of
marks. -/
theorem sampler_exists (hb : Measurable b) (hi : Integrable b (rowMeasure d))
    (hd : Nonempty (RowIndex d)) :
    ∃ ν : Measure (RowIndex d × ℝ), IsProbabilityMeasure ν ∧
      SamplesRows (fun i u => b (i,u)) volume fun f => (intensity b:ℝ) *
        ∫ z, (marked b).indicator (fun y => f (markRow b y) y.2) z ∂ν := by
  have hf (f : RowIndex d × Bool → ℝ → ℝ) (hf : Measurable (Function.uncurry f))
      (hL : ∃ L : ℝ, ∀ i u, |f i u| ≤ L) :
      Measurable (fun y : RowIndex d × ℝ => f (markRow b y) y.2) ∧
      Integrable (fun y => |b y| * f (markRow b y) y.2) (rowMeasure d) := by
    obtain ⟨L,hL⟩ := hL
    have h₁ : Measurable fun y : RowIndex d × ℝ => f (markRow b y) y.2 :=
      hf.comp ((markRow_measurable hb).prodMk measurable_snd)
    exact ⟨h₁,hi.abs.mul_bdd h₁.aestronglyMeasurable (c := L) (ae_of_all _ fun y => hL _ _)⟩
  have hr : (intensity b:ℝ) = ∫ z, |b z| ∂rowMeasure d := rfl
  by_cases h₀ : (intensity b:ℝ) = 0
  · obtain ⟨i₀⟩ := hd
    refine ⟨Measure.dirac (i₀,0),inferInstance,fun f hm hL => ?_⟩
    obtain ⟨h₁,h₂⟩ := row_hasSum (hf f hm hL).2
    refine ⟨h₁,?_⟩
    have h₃ : ∫ y, |b y| * f (markRow b y) y.2 ∂rowMeasure d = 0 := by
      have h₄ := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg (b z)) hi.abs).mp
        (hr.symm.trans h₀)
      refine integral_eq_zero_of_ae (h₄.mono fun y hy => ?_)
      have h₅ : |b y| = 0 := hy
      simp [h₅]
    simp only [h₀,zero_mul]
    rw [h₃] at h₂
    exact h₂
  have hr₀ : 0 < (intensity b:ℝ) := lt_of_le_of_ne (intensity b).2 (Ne.symm h₀)
  obtain ⟨w,hw⟩ : ∃ w : RowIndex d × ℝ → ℝ≥0, w = fun y => Real.toNNReal (|b y|/intensity b) :=
    ⟨_,rfl⟩
  have hwm : Measurable w := by
    rw [hw]; exact (hb.abs.div_const _).real_toNNReal
  have hw' (y) : (w y:ℝ) = |b y|/intensity b := by
    rw [hw]; exact Real.coe_toNNReal _ (by positivity)
  have hint (F : RowIndex d × ℝ → ℝ) :
      ∫ y, F y ∂(rowMeasure d).withDensity (fun y => (w y:ℝ≥0∞)) =
        ∫ y, |b y|/intensity b*F y ∂rowMeasure d := by
    rw [integral_withDensity_eq_integral_smul hwm]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only
      rw [NNReal.smul_def,smul_eq_mul,hw'])
  refine ⟨(rowMeasure d).withDensity (fun y => (w y:ℝ≥0∞)),⟨?_⟩,fun f hm hL => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have h₁ : ∫⁻ y, (w y:ℝ≥0∞) ∂rowMeasure d =
        ENNReal.ofReal (∫ y, |b y|/intensity b ∂rowMeasure d) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi.abs.div_const _)
        (ae_of_all _ fun y => by positivity)]
      refine lintegral_congr fun y => ?_
      rw [hw]; rfl
    rw [h₁,integral_div,← hr,div_self h₀,ENNReal.ofReal_one]
  · obtain ⟨h₁,h₂⟩ := row_hasSum (hf f hm hL).2
    refine ⟨h₁,?_⟩
    have h₃ : (intensity b:ℝ)*∫ z, (marked b).indicator (fun y => f (markRow b y) y.2) z
        ∂(rowMeasure d).withDensity (fun y => (w y:ℝ≥0∞)) =
        ∫ y, |b y| * f (markRow b y) y.2 ∂rowMeasure d := by
      rw [hint,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      by_cases hy : b y = 0
      · have : y ∉ marked b := fun h => h hy
        rw [Set.indicator_of_notMem this,hy]; simp
      · rw [Set.indicator_of_mem (show y ∈ marked b from hy)]
        field_simp
    rw [← h₃] at h₂
    exact h₂

end RowSum
end Kpz.ThermalPressure
