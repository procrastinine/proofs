module

public import Mbl.Counting.PowerDrop
public import Mbl.Counting.ScaleDecayPatch

/-!
# Recovering transfer probabilities from the integrated short average

The real part of the measured characteristic function is an
autocorrelation. Averaging first over angles turns it into the
expectation of the nonnegative function 1/(1+x²). Consequently the
dyadic estimates on the time average extend to all times.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.PowerDecay

open MeasureTheory Filter Real Mbl.Limits ScaleDecay PowerDrop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : ℝ → Dynamics E} {x : E} {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]
    {T S ε : ℝ}
    (hx : ‖x‖ = 1)
    (hc : ∀ t a : ℝ, (charFun (ν t) a).re = (U a).autocorrelation x t)

include hc in
omit [CompleteSpace E] in
theorem measurable_correlation (t : ℝ) : Measurable (fun a => (U a).autocorrelation x t) := by
  simp_rw [← hc]
  exact (Complex.continuous_re.comp continuous_charFun).measurable

include hx hc

omit [CompleteSpace E] in
theorem integrable_test (hT : 0 < T) :
    IntervalIntegrable (fun t => 2*(T-t)/T^2 * test (ν t)) volume 0 T := by
  simp_rw [test,hc]
  exact Escape.weighted_integrable hx (measurable_correlation hc) hT

/-- The full integrated mean is the triangularly sampled expectation
of the resolvent of the squared transfer. -/
theorem weight_eq (hT : 0 < T) :
    weight U x T = triangular (fun t => test (ν t)) T := by
  simp_rw [test,hc]
  exact (Escape.triangular_integral hx (measurable_correlation hc) hT).symm

omit hx hc [CompleteSpace E] in
private theorem test_nonneg (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : 0 ≤ test ρ := by
  rw [resolvent]
  exact integral_nonneg fun _ => by positivity

omit hx hc [CompleteSpace E] in
private theorem density_le (hT : 0 < T) (hS : T ≤ S) (hs : S ≤ 2*T)
    (t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
    2*(T-t)/T^2 ≤ 2 * (2*(S-t)/S^2) := by
  have hs₀ : 0 < S := hT.trans_le hS
  calc 2*(T-t)/T^2
    _ = 2/T * (1-t/T) := by field_simp
    _ ≤ (2*(2/S)) * (1-t/S) := by
      refine mul_le_mul ?_ (sub_le_sub_left (div_le_div_of_nonneg_left ht.1.le hT hS) _)
        (sub_nonneg.mpr ((div_le_one hT).mpr ht.2)) (by positivity)
      rw [← mul_div_assoc, div_le_div_iff₀ hT hs₀]
      linarith
    _ = 2 * (2*(S-t)/S^2) := by field_simp

/-- Extending a time window by at most a factor two can reduce the
integrated weight by at most a factor two. -/
theorem longer (hT : 0 < T) (hS : T ≤ S) (hs : S ≤ 2*T) :
    weight U x T ≤ 2 * weight U x S := by
  have hs₀ := hT.trans_le hS
  rw [weight_eq hx hc hT,weight_eq hx hc hs₀,triangular,triangular,
    intervalIntegral.integral_of_le hT.le,intervalIntegral.integral_of_le hs₀.le,
    ← integral_const_mul]
  have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀.le).mp
    (integrable_test hx hc hs₀)).const_mul (2:ℝ)
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 S)]
      (fun t => 2 * (2*(S-t)/S^2 * test (ν t))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sq_nonneg _)) (test_nonneg _))
  have hsub : Set.Ioc 0 T ⊆ Set.Ioc 0 S := Set.Ioc_subset_Ioc le_rfl hS
  refine le_trans ?_ (setIntegral_mono_set hi hn (Eventually.of_forall hsub))
  refine integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (integrable_test hx hc hT))
    (IntegrableOn.mono_set hi hsub) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_le hT hS hs t ht) (test_nonneg _)

private theorem observe (hT : 0 < T) (R δ : ℝ) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hobs : ∀ t, |t| ≤ T → f t / (1+R^2) ≤ test (ν t) + δ) :
    triangular f T ≤ (1+R^2) * (weight U x T + δ) := by
  rw [mul_comm, ← div_le_iff₀ (by positivity), weight_eq hx hc hT,
    ← Block.triangular_constant hT δ, triangular, triangular, triangular,
    ← intervalIntegral.integral_div]
  have he : IntervalIntegrable (fun t => 2*(T-t)/T^2 * δ) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [← intervalIntegral.integral_add (integrable_test hx hc hT) he]
  simp only [intervalIntegral.integral_of_le hT.le]
  refine integral_mono_of_nonneg ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      ((integrable_test hx hc hT).add he)) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr ht.2)) (sq_nonneg _)) (hf _)) (by positivity)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [mul_div_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (hobs t (by rw [abs_of_pos ht.1]; exact ht.2))
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sq_nonneg _))

theorem line (hT : 0 < T) (R : ℝ) :
    Escape.sampledReal ν T R ≤ (1+R^2) * weight U x T := by
  rw [← add_zero (weight U x T)]
  exact observe hx hc hT R 0 _ (fun _ => measureReal_nonneg) fun t _ => by
    rw [add_zero]
    exact transfer_le_test (ν t) R

/-- An estimate on a finite rectangle of angles and times suffices.
The bound is independent of the dimension of the box. -/
theorem patch (X : QuasimodeBox) (hT : 0 < T) (he : 0 ≤ ε)
    (hd : Close X ν T ε) (R : ℝ) :
    X.p T R ≤ (1+R^2) * (weight U x T + (ε + 2 * exp (-T))) := by
  refine observe hx hc hT R _ _ (fun _ => inRange_nonneg _ _ _ _ _) ?_
  intro t ht
  rw [← X.law_inRange]
  exact (transfer_le_test _ R).trans (test_compare hT.le he fun a => hd t a ht)

end Mbl.Counting.PowerDecay
