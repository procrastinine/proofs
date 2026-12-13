module

public import Mbl.TraceBasis.Tower

/-!
# A simultaneous approximation criterion for a tower of measurements

A basis in the normalized trace completion has a root mean square
prediction error, obtained by continuous extension from finite blocks.
There is a basis of zero error if and only if the trace defects tend
to zero. One such basis has approximants within 17 times the square
root of the defect at every scale. Every zero-error basis obeys the
converse bound with constant 1 / √2.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Filter UniformSpace
open scoped Topology

namespace Tower

variable (T : Tower) {m l : ℕ}

/-- The continuous extension of the root mean square prediction error. -/
def rms : T.Limit → ℝ := Completion.extension Local.mistake

lemma rms_continuous : Continuous T.rms := Completion.uniformContinuous_extension.continuous

lemma rms_coe (x : Local T) : T.rms x = x.mistake :=
  Completion.extension_coe Local.lipschitz.uniformContinuous x

lemma rms_point (U : Field (T.layer m)) : T.rms (T.point U) = Real.sqrt U.error :=
  T.rms_coe ⟨m, U⟩

theorem rms_lipschitz : LipschitzWith 1 T.rms := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  refine Completion.induction_on₂ x y (p := fun x y => dist (T.rms x) (T.rms y) ≤ dist x y)
    (isClosed_le ((T.rms_continuous.comp continuous_fst).dist
      (T.rms_continuous.comp continuous_snd)) (continuous_fst.dist continuous_snd)) ?_
  intro a b
  rw [rms_coe, rms_coe, Completion.dist_eq]
  simpa using Local.lipschitz.dist_le_mul a b

/-- Exact prediction means zero error in the trace completion. -/
def Exact (x : T.Limit) : Prop := T.rms x = 0

/-- A lower bound valid for every exact basis and every finite layer. -/
theorem lower {x : T.Limit} (hx : T.Exact x) (U : Field (T.layer m)) :
    Real.sqrt (T.e m / 2) ≤ dist x (T.point U) := by
  have h := T.rms_lipschitz.dist_le_mul x (T.point U)
  rw [show T.rms x = 0 from hx, rms_point, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), NNReal.coe_one, one_mul] at h
  refine (Real.sqrt_le_sqrt ?_).trans h
  change (T.layer m).defect / 2 ≤ U.error
  linarith only [U.defect_le]

/-- If an exact basis exists, the finite defects must tend to zero. -/
theorem necessary {x : T.Limit} (hx : T.Exact x) :
    Tendsto T.e atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x
    (Real.sqrt (ε / 2)) (by positivity)
  have hb := (T.lower hx a.basis).trans_lt ha
  have hc : T.e a.level < ε := by
    have hd := (Real.sqrt_lt_sqrt_iff (div_nonneg (T.nonneg a.level) (by norm_num : (0 : ℝ) ≤ 2))).mp hb
    linarith only [hd]
  filter_upwards [eventually_ge_atTop a.level] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (T.nonneg n)]
  exact (T.antitone hn).trans_lt hc

/-- A point represented at one level with nearly optimal error. -/
def Good (n : ℕ) (x : T.Limit) : Prop :=
  ∃ U : Field (T.layer n), T.point U = x ∧ U.error ≤ 2 * T.e n

lemma start : ∃ x, T.Good 0 x := by
  obtain ⟨U, hU⟩ := Field.initial (T.layer 0)
  exact ⟨T.point U, U, rfl, hU⟩

lemma update {x : T.Limit} (h : m < l) (hx : T.Good m x) :
    ∃ y, T.Good l y ∧ dist y x ^ 2 ≤ 16 * T.e m + 8 * T.e l := by
  obtain ⟨U, rfl, hu⟩ := hx
  obtain ⟨V, hv, hd⟩ := (T.carry h.le U).update (e := T.e m) (by rwa [carry_error])
  refine ⟨T.point V, ⟨V, rfl, hv⟩, ?_⟩
  rw [← T.point_carry h.le U, point_square]
  exact hd

/-- One convergent sequence of measurable bases, with the geometric
choice of update scales and explicit error at every scale. -/
theorem approximate (he : Tendsto T.e atTop (𝓝 0)) :
    ∃ k V x, Approximation T.e T.Good k V x ∧ T.Exact x := by
  obtain ⟨k, V, x, h⟩ := simultaneous_limit T.nonneg T.antitone he T.start
    (fun _ _ h _ hx => T.update h hx)
  have hk := he.comp h.scales.strict.tendsto_atTop
  have hs : Tendsto (fun n => T.rms (V n)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n => Real.sqrt (2 * T.e (k n))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero, Real.sqrt_zero] using
        (hk.const_mul (2 : ℝ)).sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun n => ?_) (fun n => ?_)
    · obtain ⟨U, hu, _⟩ := h.good n
      rw [← hu, rms_point]
      exact Real.sqrt_nonneg _
    · obtain ⟨U, hu, he'⟩ := h.good n
      rw [← hu, rms_point]
      exact Real.sqrt_le_sqrt he'
  exact ⟨k, V, x, h, tendsto_nhds_unique ((T.rms_continuous.tendsto x).comp h.limit) hs⟩

/-- An exact basis admitting simultaneous bounds at all finite levels. -/
theorem simultaneous (he : Tendsto T.e atTop (𝓝 0)) :
    ∃ x : T.Limit, T.Exact x ∧ ∀ n, ∃ U : Field (T.layer n),
      Real.sqrt (T.e n / 2) ≤ dist x (T.point U) ∧
      dist x (T.point U) ≤ 17 * Real.sqrt (T.e n) := by
  obtain ⟨k, V, x, h, hx⟩ := T.approximate he
  refine ⟨x, hx, fun n => ?_⟩
  obtain ⟨j, hj, hd⟩ := h.all n
  obtain ⟨U, hu, _⟩ := h.good j
  exact ⟨T.carry hj U, T.lower hx _, by rwa [point_carry, hu]⟩

/-- Equivalence between vanishing trace defects and exact prediction. -/
theorem criterion : Tendsto T.e atTop (𝓝 0) ↔ ∃ x : T.Limit, T.Exact x := by
  constructor
  · intro he
    obtain ⟨x, hx, _⟩ := T.simultaneous he
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact T.necessary hx

end Tower

end Mbl.TraceBasis
