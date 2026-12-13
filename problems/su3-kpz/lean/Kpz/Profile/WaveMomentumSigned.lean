module

public import Kpz.Profile.WaveMomentumContinuity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Testing bounded responses against integrable functions

Adding two to a response of absolute value at most one gives a
positive density. The constant disappears from the limiting formula.
Uniform boundedness then allows approximation of an integrable
momentum test in the first norm of the original packet.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace Kpz.Profile.UniformColour.Certificate.Clock.Weak

variable {Ω : Type*} [MeasurableSpace Ω] {p : Ω → ℝ} {a : Ω → ℝ}
  {η : Measure Ω} [IsProbabilityMeasure η] {A : ℝ → Ω → ℝ}

private lemma signed_phase (η : Measure Ω) [IsProbabilityMeasure η] (hp : Measurable p)
    (ha : Measurable a) (hu : ∀ y, |a y| ≤ 1) (s : ℝ) :
    (∫ y, ((2+a y:ℝ):ℂ)*phase (s*p y) ∂η) =
      (∫ y, 2*phase (s*p y) ∂η) + (∫ y, phase (s*p y)*(a y:ℂ) ∂η) := by
  have hi : Integrable (fun y => phase (s*p y)) η :=
    (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_I_mul_ofReal _).le)
  have hj : Integrable (fun y => phase (s*p y)*(a y:ℂ)) η := by
    refine hi.mul_bdd (c:=1) ha.complex_ofReal.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hu y
  rw [← integral_add (hi.const_mul _) hj]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [Complex.ofReal_add,Complex.ofReal_ofNat,add_mul,mul_comm (a y : ℂ)]

omit [IsProbabilityMeasure η] in
private lemma signed_test {g : Ω → ℝ} (hg : Integrable g η)
    (ha : Measurable a) (hu : ∀ y, |a y| ≤ 1) :
    (∫ y, (2+a y)*g y ∂η) =
      (∫ y, 2*g y ∂η) + (∫ y, a y*g y ∂η) := by
  have hj : Integrable (fun y => a y*g y) η := hg.bdd_mul (c:=1)
    ha.aestronglyMeasurable (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hu y)
  simp_rw [add_mul]
  exact integral_add (hg.const_mul _) hj

private lemma constant_shift (η : Measure Ω) [IsProbabilityMeasure η]
    (ha : Measurable a) (hu : ∀ y, |a y| ≤ 1) :
    0 < ∫ y, 2+a y ∂η := by
  have hi : Integrable a η := (integrable_const (1:ℝ)).mono' ha.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hu y)
  have hh := integral_mono (integrable_const (μ := η) (1:ℝ)) ((integrable_const 2).add hi)
    (fun y => show (1:ℝ) ≤ 2+a y by linarith [(abs_le.mp (hu y)).1])
  exact
    (show (0:ℝ) < ∫ _, (1:ℝ) ∂η by simp).trans_le hh

variable (hp : Measurable p) (ha : Measurable a) (hu : ∀ y, |a y| ≤ 1)
    (hm : ∀ᶠ N in atTop, Measurable (A N) ∧ ∀ y, |A N y| ≤ 1)
    (h : ∀ s, Tendsto (fun N => ∫ y, phase (s*p y)*(A N y:ℂ) ∂η) atTop
      (𝓝 (∫ y, phase (s*p y)*(a y:ℂ) ∂η)))

include hp ha hu hm h

theorem signed (g : ℝ →ᵇ ℝ) :
    Tendsto (fun N => ∫ y, A N y * g (p y) ∂η) atTop (𝓝 (∫ y, a y * g (p y) ∂η)) := by
  have h₀ := constant_shift η ha hu
  have h₁ : ∀ᶠ N in atTop, Measurable (fun y => 2+A N y) ∧ ∀ y, 0 ≤ 2+A N y := by
    filter_upwards [hm] with N hN
    exact ⟨measurable_const.add hN.1,fun y => by linarith [(abs_le.mp (hN.2 y)).1]⟩
  have h₂ (s : ℝ) : Tendsto
      (fun N => ∫ y, ((2+A N y:ℝ):ℂ)*phase (s*p y) ∂η) atTop
      (𝓝 (∫ y, ((2+a y:ℝ):ℂ)*phase (s*p y) ∂η)) := by
    rw [signed_phase η hp ha hu]
    refine ((h s).const_add _).congr' ?_
    filter_upwards [hm] with N hN
    exact (signed_phase η hp hN.1 hN.2 s).symm
  have ht := bounded (a := fun y => 2+a y) hp (measurable_const.add ha)
    (fun y => show 0 ≤ 2+a y by linarith [(abs_le.mp (hu y)).1]) h₀ h₁ h₂ g
  have hi : Integrable (fun y => g (p y)) η :=
    (integrable_map_measure g.continuous.aestronglyMeasurable hp.aemeasurable).mp
      (g.integrable _)
  rw [signed_test hi ha hu] at ht
  have hs := ht.const_sub (∫ y, 2*g (p y) ∂η)
  rw [sub_add_cancel_left] at hs
  have hl := hs.neg
  rw [neg_neg] at hl
  refine hl.congr' ?_
  filter_upwards [hm] with N hN
  rw [signed_test hi hN.1 hN.2,sub_add_cancel_left,neg_neg]

omit hp ha hu hm h [IsProbabilityMeasure η] in
private lemma change_test {f g : Ω → ℝ} (hf : Integrable f η) (hg : Integrable g η)
    (ha : Measurable a) (hu : ∀ y, |a y| ≤ 1) :
    |(∫ y, a y*f y ∂η)-(∫ y, a y*g y ∂η)| ≤ ∫ y, ‖f y-g y‖ ∂η := by
  have hb : ∀ᵐ y ∂η, ‖a y‖ ≤ 1 := .of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact hu y
  rw [← integral_sub (hf.bdd_mul ha.aestronglyMeasurable hb)
    (hg.bdd_mul ha.aestronglyMeasurable hb),← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.sub hg).norm (.of_forall fun y => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hu y)

theorem integrable_test {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun y => f (p y)) η) :
    Tendsto (fun N => ∫ y, A N y * f (p y) ∂η) atTop (𝓝 (∫ y, a y * f (p y) ∂η)) := by
  have hj := (integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mpr hi
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hε',hg⟩ := hj.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/4 by positivity)
  have hm' : Measurable (fun x => ‖f x-g x‖) := (hf.sub g.continuous.measurable).norm
  rw [integral_map hp.aemeasurable hm'.aestronglyMeasurable] at hε'
  have hk : Integrable (fun y => g (p y)) η :=
    (integrable_map_measure g.continuous.aestronglyMeasurable hp.aemeasurable).mp hg
  filter_upwards [hm,Metric.tendsto_nhds.mp (signed hp ha hu hm h g) (ε/3) (by positivity)]
    with N hN hgap
  rw [Real.dist_eq] at hgap ⊢
  have h₁ := (change_test hi hk hN.1 hN.2).trans hε'
  have h₂ := (change_test hi hk ha hu).trans hε'
  rw [abs_lt] at hgap ⊢
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [hgap.1,hgap.2,h₁.1,h₁.2,h₂.1,h₂.2]

end Kpz.Profile.UniformColour.Certificate.Clock.Weak
