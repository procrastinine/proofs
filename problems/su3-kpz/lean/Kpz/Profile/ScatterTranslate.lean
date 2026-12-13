import Kpz.Profile.ScatterCircle
import Kpz.Profile.ScatterRegister

/-!
# From variation on circles to integrated translations

A partition into equally spaced angles gives an average translation
estimate without derivatives. Each subinterval has the same expected
increment because the law of every plane is rotation invariant.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ENNReal

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]

/-- Rotate one plane. -/
def act (k : α) (u : unitaryGroup d ℂ) (p : α → Plane d) := pairRotation k k u p

lemma act_apply (k : α) (u : unitaryGroup d ℂ) (p : α → Plane d) :
    act k u p k = rotatePlane u (p k) := by simp [act, pairRotation]

lemma act_other {k l : α} (h : l ≠ k) (u : unitaryGroup d ℂ) (p : α → Plane d) :
    act k u p l = p l := by simp [act, pairRotation, h]

lemma act_commute {k l : α} (h : l ≠ k) (u v : unitaryGroup d ℂ) (p : α → Plane d) :
    act k u (act l v p) = act l v (act k u p) := by
  funext i
  by_cases hi : i = k
  · subst i
    rw [act_apply, act_other h.symm, act_other h.symm, act_apply]
  by_cases hi' : i = l
  · subst i
    rw [act_other h, act_apply, act_apply, act_other h]
  simp only [act_other hi, act_other hi']

lemma act_mul (k : α) (u v : unitaryGroup d ℂ) (p : α → Plane d) :
    act k (u * v) p = act k u (act k v p) := pairRotation_mul k k u v p

lemma act_one (k : α) (p : α → Plane d) : act k 1 p = p := by
  funext i
  by_cases hi : i = k
  · subst i
    rw [act_apply]
    apply Subtype.ext
    change rotate (1 : Matrix d d ℂ) (p k).val = _
    simp [rotate]
  exact act_other hi 1 p

lemma act_continuous (k : α) : Continuous (Function.uncurry (act (d := d) k)) :=
  continuous_pairRotation k k

lemma continuous_act (k : α) (u : unitaryGroup d ℂ) : Continuous (act k u) :=
  (act_continuous k).comp (continuous_const.prodMk continuous_id)

lemma act_preserving (hν : Invariant ν) (k : α) (u : unitaryGroup d ℂ) :
    MeasurePreserving (act k u) (Measure.pi ν) (Measure.pi ν) :=
  pairRotation_preserving k k ν hν u

lemma integral_act (hν : Invariant ν) (k : α) (u : unitaryGroup d ℂ)
    {f : (α → Plane d) → ℝ} (hf : Continuous f) :
    (∫ p, f (act k u p) ∂Measure.pi ν) = ∫ p, f p ∂Measure.pi ν := by
  rw [← integral_map (act_preserving hν k u).measurable.aemeasurable hf.aestronglyMeasurable,
    (act_preserving hν k u).map_eq]

/-- Mean absolute oscillation under a rotation of one coordinate. -/
def translation (ν : α → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (α → Plane d) → ℝ) (k : α) (u : unitaryGroup d ℂ) : ℝ :=
  ∫ p, |f (act k u p) - f p| ∂Measure.pi ν

variable {f : (α → Plane d) → ℝ} {k : α} {V : ℝ}

lemma translation_nonneg (ν : α → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (α → Plane d) → ℝ) (k : α) (u : unitaryGroup d ℂ) : 0 ≤ translation ν f k u :=
  integral_nonneg fun _ => abs_nonneg _

lemma translation_one : translation ν f k 1 = 0 := by simp [translation, act_one]

lemma translation_mul (hν : Invariant ν) (hf : Continuous f) (k : α)
    (u v : unitaryGroup d ℂ) :
    translation ν f k (u * v) ≤ translation ν f k u + translation ν f k v := by
  let g (u : unitaryGroup d ℂ) (p : α → Plane d) := |f (act k u p) - f p|
  have hc (u : unitaryGroup d ℂ) : Continuous (g u) :=
    ((hf.comp (continuous_act k u)).sub hf).abs
  have h₁ : Integrable (fun p => g u (act k v p)) (Measure.pi ν) :=
    Coherent.integrable_cont ((hc u).comp (continuous_act k v))
  have h₂ := Coherent.integrable_cont (ν := Measure.pi ν) (hc v)
  change (∫ p, g (u * v) p ∂Measure.pi ν) ≤ (∫ p, g u p ∂Measure.pi ν) +
    (∫ p, g v p ∂Measure.pi ν)
  rw [← integral_act hν k v (hc u), ← integral_add h₁ h₂]
  refine integral_mono (Coherent.integrable_cont (hc _)) (h₁.add h₂) ?_
  intro p
  simp only [g, act_mul]
  exact abs_sub_le _ _ _

/-- Unit circle action on the range of a projection. -/
def turnAngle (E : Plane d) (θ : ℝ) : unitaryGroup d ℂ :=
  ⟨angular E θ, Matrix.mem_unitaryGroup_iff'.mpr (angular_unitary E θ)⟩

lemma turnAngle_zero (E : Plane d) : turnAngle E 0 = 1 := by
  apply Subtype.ext
  change angular E 0 = 1
  simp [angular, phaseAction]

lemma turnAngle_mul (E : Plane d) (θ φ : ℝ) :
    turnAngle E θ * turnAngle E φ = turnAngle E (θ + φ) :=
  Subtype.ext (angular_add E θ φ)

lemma act_angle (p : α → Plane d) (k : α) (E : Plane d) (θ : ℝ) :
    act k (turnAngle E θ) p = varyAngle p k E θ := by
  funext i
  by_cases hi : i = k
  · subst i
    rw [act_apply, varyAngle, Function.update_self]
    rfl
  rw [act_other hi, varyAngle, Function.update_of_ne hi]

/-- Full-period variation bound, uniform over starting planes and
generating projections. -/
def CircleBound (f : (α → Plane d) → ℝ) (k : α) (V : ℝ) : Prop :=
  ∀ p E, eVariationOn (fun θ => f (varyAngle p k E θ)) (Set.Icc 0 (2 * π)) ≤
    ENNReal.ofReal V

set_option maxHeartbeats 500000 in
lemma CircleBound.partition (hV : 0 ≤ V) (h : CircleBound f k V)
    (p : α → Plane d) (E : Plane d) {θ : ℝ} (hθ : 0 ≤ θ)
    {n : ℕ} (hn : (n : ℝ) * θ ≤ 2 * π) :
    (∑ i ∈ Finset.range n, |f (act k (turnAngle E θ) (act k (turnAngle E (i * θ)) p)) -
      f (act k (turnAngle E (i * θ)) p)|) ≤ V := by
  let a (i : ℕ) := (i : ℝ) * θ
  have ha : Monotone a := fun _ _ h' => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h') hθ
  have hs (i : ℕ) (hi : i ≤ n) : a i ∈ Set.Icc 0 (2 * π) :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hθ, (ha hi).trans hn⟩
  have he (i : ℕ) : θ + i * θ = a (i + 1) := by simp [a, add_mul, add_comm]
  apply (ENNReal.ofReal_le_ofReal_iff hV).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine le_trans ?_ (h p E)
  have ht := eVariationOn.sum_le_of_monotoneOn_Iic
    (f := fun θ => f (varyAngle p k E θ)) (ha.monotoneOn _) hs
  simp only [edist_dist, Real.dist_eq] at ht
  simp only [← act_mul, turnAngle_mul, he]
  simp only [act_angle]
  exact ht

private lemma mean_partition {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n : ℕ} {D V : ℝ} (F : ℕ → X → ℝ)
    (hi : ∀ i ∈ Finset.range n, Integrable (F i) μ)
    (he : ∀ i, (∫ p, F i p ∂μ) = D)
    (h : ∀ p, ∑ i ∈ Finset.range n, F i p ≤ V) : (n : ℝ) * D ≤ V := by
  calc
    _ = ∫ p, ∑ i ∈ Finset.range n, F i p ∂μ := by
      rw [integral_finsetSum _ hi]
      simp [he]
    _ ≤ ∫ _ : X, V ∂μ :=
      integral_mono (integrable_finsetSum _ hi) (integrable_const _) h
    _ = _ := by simp

private lemma mean_rotations (hν : Invariant ν) (hf : Continuous f)
    (k : α) (u : unitaryGroup d ℂ) (v : ℕ → unitaryGroup d ℂ) (n : ℕ)
    (h : ∀ p, ∑ i ∈ Finset.range n,
      |f (act k u (act k (v i) p)) - f (act k (v i) p)| ≤ V) :
    (n : ℝ) * translation ν f k u ≤ V := by
  let g (p : α → Plane d) := |f (act k u p) - f p|
  have hc : Continuous g := ((hf.comp (continuous_act k u)).sub hf).abs
  have hi (i : ℕ) (_ : i ∈ Finset.range n) : Integrable (fun p => g (act k (v i) p))
      (Measure.pi ν) := Coherent.integrable_cont (hc.comp (continuous_act k (v i)))
  have he (i : ℕ) : (∫ p, g (act k (v i) p) ∂Measure.pi ν) = translation ν f k u :=
    integral_act hν k (v i) hc
  exact mean_partition (fun i p => g (act k (v i) p)) hi he h

lemma CircleBound.nsmul (hν : Invariant ν) (hf : Continuous f) (hV : 0 ≤ V)
    (h : CircleBound f k V) (E : Plane d) {θ : ℝ} (hθ : 0 ≤ θ)
    {n : ℕ} (hn : (n : ℝ) * θ ≤ 2 * π) :
    (n : ℝ) * translation ν f k (turnAngle E θ) ≤ V := by
  exact mean_rotations hν hf k (turnAngle E θ) (fun i => turnAngle E (i * θ)) n
    (fun p => h.partition hV p E hθ hn)

lemma CircleBound.positive_angle (hν : Invariant ν) (hf : Continuous f) (hV : 0 ≤ V)
    (h : CircleBound f k V) (E : Plane d) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ π) :
    translation ν f k (turnAngle E θ) ≤ V * θ := by
  rcases hθ.eq_or_lt with rfl | hθ
  · rw [turnAngle_zero, translation_one, mul_zero]
  let n := ⌊2 * π / θ⌋₊
  have hn : (n : ℝ) * θ ≤ 2 * π := (le_div_iff₀ hθ).mp (Nat.floor_le (by positivity))
  have hn' : 1 ≤ (n : ℝ) * θ := by
    have h₀ : 2 * π < ((n : ℝ) + 1) * θ := (div_lt_iff₀ hθ).mp (Nat.lt_floor_add_one _)
    linarith [Real.pi_gt_three]
  calc
    _ ≤ (n : ℝ) * θ * translation ν f k (turnAngle E θ) :=
      le_mul_of_one_le_left (translation_nonneg _ _ _ _) hn'
    _ = (n : ℝ) * translation ν f k (turnAngle E θ) * θ := mul_right_comm _ _ _
    _ ≤ V * θ := mul_le_mul_of_nonneg_right (h.nsmul hν hf hV E hθ.le hn) hθ.le

theorem CircleBound.angle (hν : Invariant ν) (hf : Continuous f) (hV : 0 ≤ V)
    (h : CircleBound f k V) (E : Plane d) {θ : ℝ} (hθ : |θ| ≤ π) :
    translation ν f k (turnAngle E θ) ≤ V * |θ| := by
  by_cases hθ' : 0 ≤ θ
  · rw [abs_of_nonneg hθ'] at hθ ⊢
    exact h.positive_angle hν hf hV E hθ' hθ
  have hm : θ ≤ 0 := le_of_not_ge hθ'
  rw [abs_of_nonpos hm] at hθ ⊢
  have hs : translation ν f k (turnAngle E θ) = translation ν f k (turnAngle E (-θ)) := by
    unfold translation
    have hc : Continuous fun p => |f (act k (turnAngle E θ) p) - f p| :=
      ((hf.comp (continuous_act k _)).sub hf).abs
    rw [← integral_act hν k (turnAngle E (-θ)) hc]
    simp only [← act_mul, turnAngle_mul, add_neg_cancel, turnAngle_zero, act_one, abs_sub_comm]
  exact hs.trans_le (h.positive_angle hν hf hV E (neg_nonneg.mpr hm) hθ)

end Kpz.Profile.Scatter
