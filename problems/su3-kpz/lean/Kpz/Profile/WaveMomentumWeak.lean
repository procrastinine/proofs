module

public import Kpz.Profile.WaveMomentumConditional
public import Kpz.Profile.WaveMomentumPositive

/-!
# Weak convergence of the increments of the spatial height

A single packet at each scale determines the limiting change in the
height from its value at zero. No pointwise limit of the response is
needed. The spatial chord, multiplied by the density that recovers the
cut measure, is an integrable test for the packet.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock.Packet

open Kpz.Transport

variable {Ω : Type*} [MeasurableSpace Ω] {P : Packet Ω} {M : ℝ → ℝ → ℝ}

private def chordTest (x k : ℝ) := (cutWeight k).toReal * ‖1-phase (x*k)‖^2

private lemma chord_test_measurable (x : ℝ) : Measurable (chordTest x) :=
  cutWeight_measurable.ennreal_toReal.mul (by unfold phase; fun_prop)

private lemma chord_integrable (hs : ScaleLaw P.toCut) (hc : UnitCost P.toCut) (x : ℝ) :
    Integrable (fun y => chordTest x (P.p 0 y)) (P.law : Measure Ω) := by
  have hi := (single_abs (D:=P.toCut) P.momentum hs hc x).1
  have hm : Measurable (fun y => cutWeight (P.p 0 y)) := cutWeight_measurable.comp (P.momentum 0)
  dsimp only [toCut] at hi
  rw [integrable_withDensity_iff_integrable_smul' hm (by simp [cutWeight])] at hi
  exact hi

private lemma chord_integral (P : Packet Ω) (x : ℝ) (Z : Ω → ℝ) :
    (∫ y, Z y * chordTest x (P.p 0 y) ∂(P.law : Measure Ω)) =
      ∫ y, ‖1-phase (x*P.p 0 y)‖^2 * Z y ∂P.toCut.ν := by
  have hm : Measurable (fun y => cutWeight (P.p 0 y)) := cutWeight_measurable.comp (P.momentum 0)
  dsimp only [toCut]
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp [cutWeight])]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,chordTest,mul_comm,mul_assoc]

namespace OneTime

/-- The formula for an increment uses the original momentum, with
the Jacobian of the packet already cancelled. -/
theorem increment_formula (ht : P.OneTime M) {R : ℝ → ℝ} (hr : Measurable R) (x : ℝ) :
    P.increment R x = ∫ k, R k * (1-cos (k*x))/(π*k^2) := by
  let f := fun k => ‖1-phase (x*(-k))‖^2 * R k
  have hf : Measurable f := by unfold f phase; fun_prop
  have hp : Measurable fun y => -P.p 0 y := (P.momentum 0).neg
  have he := integral_map (μ:=P.toCut.ν) hp.aemeasurable hf.aestronglyMeasurable
  rw [ht.cut_momentum] at he
  simp only [f,neg_neg] at he
  have hd : Measurable (fun k => ENNReal.ofReal (weight 1 k / (2*π))) := by
    unfold weight
    fun_prop
  rw [increment,← he,momentumMeasure,integral_withDensity_eq_integral_toReal_smul hd (by simp)]
  apply integral_congr_ae
  filter_upwards with k
  have hn : 0 ≤ weight 1 k / (2*π) := div_nonneg (weight_nonneg _ _) (by positivity)
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul,(Window.chord_cost _ _).1,
    mul_neg,cos_neg,mul_comm x k,weight,show (-1-1:ℝ) = -2 by norm_num,
    Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs]
  ring

theorem weak (ht : P.OneTime M) (hm : ∀ᶠ N in atTop, Measurable (M N))
    (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1)
    (hf : P.toCut.Finite) (hs : ScaleLaw P.toCut) (hc : UnitCost P.toCut) (x : ℝ) :
    Tendsto (fun N => P.increment (M N) x) atTop
      (𝓝 (P.toCut.limitNorm x^2 - P.toCut.limitNorm 0^2)) := by
  have h := real_average (P:=P) (Z:=fun y => cos (P.ω y)) hf P.frequency.cos
    (fun _ => abs_cos_le_one _) (ht.real_test hm)
  have he : P.toCut.limitNorm x^2 - P.toCut.limitNorm 0^2 =
      ∫ y, cos (P.ω y) * chordTest x (P.p 0 y) ∂(P.law : Measure Ω) := by
    rw [← (h x).2,← (h 0).2,← integral_sub (h x).1 (h 0).1,chord_integral]
    exact integral_congr_ae (.of_forall fun _ => loss_difference _ _ _)
  rw [he]
  refine (ht.test_integrable hm hb (chord_test_measurable x) (chord_integrable hs hc x)).congr'
    (.of_forall fun N => ?_)
  exact chord_integral P x (fun y => M N (-P.p 0 y))

end OneTime

end Kpz.Profile.UniformColour.Certificate.Clock.Packet
