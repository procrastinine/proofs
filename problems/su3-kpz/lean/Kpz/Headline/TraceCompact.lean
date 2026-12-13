module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# A common limit for arbitrary sets of spectral coordinates

Compactness for all the rows at once matters when the rapidities form a
continuum. To work with ordinary Borel probabilities we first include only
finitely many coordinates and set every other one equal to the identity.
A cluster point as the scale and the finite set both increase then tests
every fixed cylinder. In particular no assumption about a Borel map into
an uncountable product is needed.
-/

@[expose] public section
noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline.Static

abbrev GaugeAngle := ↥(Icc (-(π / 2)) (π / 2))
abbrev UnitSpin := ↥(Metric.sphere (0 : ℂ) 1)

/-- The Borel space on the compact product, with the momentum recorded
by its arctangent. -/
def Views (I : Type*) := GaugeAngle × (I → UnitSpin)

namespace Views

variable {I : Type*} {Y : Type*} [MeasurableSpace Y]

instance : TopologicalSpace (Views I) :=
  inferInstanceAs (TopologicalSpace (GaugeAngle × (I → UnitSpin)))
instance : T2Space (Views I) := inferInstanceAs (T2Space (GaugeAngle × (I → UnitSpin)))
instance : CompactSpace (Views I) := inferInstanceAs (CompactSpace (GaugeAngle × (I → UnitSpin)))
instance : MeasurableSpace (Views I) := borel (Views I)
instance : BorelSpace (Views I) := ⟨rfl⟩

def angle (y : Views I) : GaugeAngle := Prod.fst y
def spin (y : Views I) (i : I) : UnitSpin := Prod.snd y i
def value (y : Views I) (i : I) : ℂ := spin y i
def decode (x : GaugeAngle) : ℝ := tan x
def momentum (y : Views I) : ℝ := decode (angle y)

def encode (x : ℝ) : GaugeAngle :=
  ⟨arctan x,(neg_pi_div_two_lt_arctan x).le,(arctan_lt_pi_div_two x).le⟩

lemma encode_continuous : Continuous encode := continuous_arctan.subtype_mk _
lemma angle_continuous : Continuous (angle (I := I)) :=
  continuous_fst (X := GaugeAngle) (Y := I → UnitSpin)
lemma spin_continuous (i : I) : Continuous (fun y : Views I => spin y i) :=
  (continuous_apply i).comp (continuous_snd (X := GaugeAngle) (Y := I → UnitSpin))
lemma value_continuous (i : I) : Continuous (fun y : Views I => value y i) :=
  continuous_subtype_val.comp (spin_continuous i)
lemma value_unit (y : Views I) (i : I) : ‖value y i‖ = 1 := by
  simpa only [value,Metric.mem_sphere,dist_zero_right] using (spin y i).property
lemma decode_measurable : Measurable decode := by
  unfold decode
  simp only [tan_eq_sin_div_cos]
  fun_prop
lemma momentum_measurable : Measurable (momentum (I := I)) :=
  decode_measurable.comp angle_continuous.measurable

private def complete (s : Finset I) (x : GaugeAngle × (↥s → UnitSpin)) : Views I := by
  classical
  exact (x.1,fun i => if h : i ∈ s then x.2 ⟨i,h⟩ else ⟨1,by simp⟩)

private lemma complete_continuous (s : Finset I) : Continuous (complete s) := by
  classical
  change Continuous (fun x : GaugeAngle × (↥s → UnitSpin) =>
    (x.1,fun i => if h : i ∈ s then x.2 ⟨i,h⟩ else (⟨1,by simp⟩ : UnitSpin)))
  apply continuous_fst.prodMk
  apply continuous_pi
  intro i
  by_cases hi : i ∈ s
  · simp only [dite_eq_left hi]
    exact (continuous_apply _).comp continuous_snd
  · simp only [dite_eq_right hi]
    exact continuous_const

private def record (p : Y → ℝ) (u : Y → I → ℂ) (hu : ∀ y i, ‖u y i‖ = 1)
    (s : Finset I) (y : Y) : Views I :=
  complete s (encode (p y),fun i => ⟨u y i,by simp [hu]⟩)

private lemma record_measurable {p : Y → ℝ} {u : Y → I → ℂ}
    (hp : Measurable p) (hm : ∀ i, Measurable (fun y => u y i))
    (hu : ∀ y i, ‖u y i‖ = 1) (s : Finset I) : Measurable (record p u hu s) :=
  (complete_continuous s).measurable.comp
    ((encode_continuous.measurable.comp hp).prodMk (Measurable.of_eval fun i : ↥s =>
      (hm i).subtype_mk))

omit [MeasurableSpace Y] in
private lemma value_record (p : Y → ℝ) (u : Y → I → ℂ)
    (hu : ∀ y i, ‖u y i‖ = 1) (s : Finset I) (y : Y) {i : I} (hi : i ∈ s) :
    value (record p u hu s y) i = u y i := by
  classical
  simp [value,spin,record,complete,hi]

/-- A single filter and limiting probability for every finite observation.
The fixed marginal will let us test against arbitrary integrable functions
of the momentum. -/
structure Cluster (μ : ℝ → Measure Y) (p : Y → ℝ) (ρ : Measure ℝ)
    (u : ℝ → Y → I → ℂ) where
  W : Filter ℝ
  proper : W.NeBot
  large : W ≤ atTop
  law : ProbabilityMeasure (Views I)
  fixed : (law : Measure (Views I)).map angle = ρ.map encode
  tests : ∀ {m : ℕ} (s : Fin m → I) (f : GaugeAngle → (Fin m → ℂ) → ℝ),
    Continuous (Function.uncurry f) →
    Tendsto (fun N => ∫ y, f (encode (p y)) (fun j => u N y (s j)) ∂μ N) W
      (𝓝 (∫ y, f (angle y) (fun j => value y (s j)) ∂(law : Measure (Views I))))

variable {μ : ℝ → Measure Y} {p : Y → ℝ} {ρ : Measure ℝ} {u : ℝ → Y → I → ℂ}

theorem compact [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ρ]
    (hp : Measurable p) (hρ : ∀ N, (μ N).map p = ρ)
    (hm : ∀ N i, Measurable fun y => u N y i) (hu : ∀ N y i, ‖u N y i‖ = 1) :
    Nonempty (Cluster μ p ρ u) := by
  classical
  let L : Filter (ℝ × Finset I) := atTop ×ˢ atTop
  let U := Ultrafilter.of L
  have hU : (U : Filter (ℝ × Finset I)) ≤ L := Ultrafilter.of_le L
  let P : (ℝ × Finset I) → ProbabilityMeasure (Views I) :=
    fun z => ProbabilityMeasure.map (⟨μ z.1,inferInstance⟩ : ProbabilityMeasure Y) (record p (u z.1) (hu z.1) z.2)
  let R := U.map P
  have hR : Tendsto P (U : Filter (ℝ × Finset I)) (𝓝 R.lim) := by
    exact R.le_nhds_lim
  refine ⟨⟨Filter.map Prod.fst (U : Filter (ℝ × Finset I)),inferInstance,
    (tendsto_fst.mono_left hU),R.lim,?_,?_⟩⟩
  · let ρ' : ProbabilityMeasure ℝ := ⟨ρ,inferInstance⟩
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P R.lim hR angle_continuous
    have hfix (z : ℝ × Finset I) : (P z).map angle = ρ'.map encode := by
      apply Subtype.ext
      change ((μ z.1).map (record p (u z.1) (hu z.1) z.2)).map angle = ρ.map encode
      rw [Measure.map_map angle_continuous.measurable
        (record_measurable hp (hm z.1) (hu z.1) z.2),← hρ z.1,
        Measure.map_map encode_continuous.measurable hp]
      rfl
    have he := tendsto_nhds_unique (ht.congr' (Eventually.of_forall hfix)) tendsto_const_nhds
    exact congrArg (fun x : ProbabilityMeasure GaugeAngle => (x : Measure GaugeAngle)) he
  · intro m s f hf
    let F : C(Views I,ℝ) :=
      ⟨fun y => f (angle y) (fun j => value y (s j)),
       hf.comp (angle_continuous.prodMk (continuous_pi fun j => value_continuous (s j)))⟩
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hR
      (BoundedContinuousFunction.mkOfCompact F)
    rw [tendsto_map'_iff]
    apply ht.congr'
    have hs : Tendsto Prod.snd (U : Filter (ℝ × Finset I)) atTop :=
      tendsto_snd.mono_left hU
    filter_upwards [hs.eventually (eventually_ge_atTop (Finset.univ.image s))] with z hz
    change (∫ x, F x ∂(μ z.1).map (record p (u z.1) (hu z.1) z.2)) = _
    rw [integral_map (record_measurable hp (hm z.1) (hu z.1) z.2).aemeasurable
      F.continuous.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change f (encode (p y)) _ = f (encode (p y)) _
    congr 1
    funext j
    exact value_record _ _ _ _ _ (hz (Finset.mem_image_of_mem s (Finset.mem_univ j)))

end Views

end Kpz.Headline.Static

