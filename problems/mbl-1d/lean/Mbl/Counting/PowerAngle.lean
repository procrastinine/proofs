module

public import Mbl.Counting.PowerIntegrated
public import Mbl.Counting.PowerRotation
public import Mbl.Counting.ScaleDecayAngle
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Weighted angular regularity

Translating a continuously differentiable family through an angle h
of magnitude at most one changes its weighted tracial norm by at most
√3 times |h| times the weighted norm of the derivative. The weight
is the two-sided exponential law used for transfer.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Real Filter ScaleDecay

/-- The angular weight has a finite second moment. -/
theorem integrable_second : Integrable (fun a : ℝ => a^2) angle := by
  have h : IntegrableOn (fun a : ℝ => exp (-a) * a^2) (Set.Ioi 0) := by
    simpa only [show (3:ℝ)-1=2 by norm_num,rpow_two] using
      GammaIntegral_convergent (by norm_num : (0:ℝ)<3)
  have i := h.integrable_indicator measurableSet_Ioi
  rw [angle,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((i.add i.comp_neg).div_const 2).congr (Eventually.of_forall fun a => ?_)
  simp only [Pi.add_apply,smul_eq_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ exp (-|a|)/2)]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · simp [Set.indicator,abs_of_neg ha,ha.not_gt,ha,div_mul_eq_mul_div]
  · simp [ha]
  · simp [Set.indicator,abs_of_pos ha,ha.not_gt,ha,div_mul_eq_mul_div]

theorem angle_second : (∫ a : ℝ, a^2 ∂angle) = 2 := by
  rw [angle_even integrable_second (fun _ => neg_sq _)]
  have h := Gamma_nat_eq_factorial 2
  rw [Gamma_eq_integral (by norm_num : (0:ℝ)<↑(2:ℕ)+1)] at h
  norm_num [rpow_two,Nat.factorial] at h
  exact h

variable {K : Type*} [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
lemma hs_continuous : Continuous (hsSq (ι := K)) := by
  unfold hsSq
  fun_prop

/-- Jensen's inequality for normalized Hilbert–Schmidt norm on a
unit interval, by pairing against the matrix integral itself. -/
theorem hs_integral {f : ℝ → Matrix K K ℂ} (hf : Continuous f) :
    hsSq (∫ t in (0:ℝ)..1, f t) ≤ ∫ t in (0:ℝ)..1, hsSq (f t) := by
  let A := ∫ t in (0:ℝ)..1, f t
  have hp : Continuous (fun t => tracePair A (f t)) :=
    (Ballistic.pairMap A).toContinuousLinearMap.continuous.comp hf
  have he : (∫ t in (0:ℝ)..1, tracePair A (f t)) = hsSq A :=
    ((Ballistic.pairMap A).toContinuousLinearMap.intervalIntegral_comp_comm
      (hf.intervalIntegrable (μ := volume) 0 1))
  have hc : Continuous (fun t => hsSq (f t)) := hs_continuous.comp hf
  have h : (∫ t in (0:ℝ)..1, 2*tracePair A (f t)) ≤ ∫ t in (0:ℝ)..1, hsSq A + hsSq (f t) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hp).intervalIntegrable _ _)
      ((continuous_const.add hc).intervalIntegrable _ _) fun t _ => ?_
    have hb := hsSq_nonneg (A-f t)
    rw [Mbl.Sun.sub_pair] at hb
    linarith
  rw [intervalIntegral.integral_const_mul,he,
    intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,one_smul] at h
  change hsSq A ≤ _
  linarith

/-- A change at fixed angle is bounded by the integral along the
straight segment in angle, with the square of its length. -/
theorem segment {f g : ℝ → Matrix K K ℂ} (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (a h : ℝ) :
    hsSq (f (a+h)-f a) ≤ h^2 * ∫ t in Set.Ioc (0:ℝ) 1, hsSq (g (a+t*h)) := by
  have hc : Continuous (fun t : ℝ => h • g (a+t*h)) := by fun_prop
  have he : (∫ t in (0:ℝ)..1, h • g (a+t*h)) = f (a+h)-f a := by
    have ht (t : ℝ) : HasDerivAt (fun u => f (a+u*h)) (h • g (a+t*h)) t := by
      have hp : HasDerivAt (fun u : ℝ => a+u*h) h t := by
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const h).const_add a
      exact (hd _).scomp t hp
    simpa only [one_mul,zero_mul,add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := 1) (fun t _ => ht t) (hc.intervalIntegrable _ _)
  have hsq (X : Matrix K K ℂ) : hsSq (h • X) = h^2 * hsSq X := by
    have hh := congrArg (fun x : ℝ => x^2) (smul_cost (h:ℂ) X)
    rw [Real.sq_sqrt (hsSq_nonneg _),mul_pow,Real.sq_sqrt (hsSq_nonneg _),
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.coe_smul] at hh
    exact hh
  have hh := hs_integral hc
  simp_rw [he,hsq] at hh
  rwa [intervalIntegral.integral_of_le zero_le_one,integral_const_mul] at hh

private lemma shift_integral {F : ℝ → ℝ} (hc : Continuous F) (hn : ∀ a, 0 ≤ F a)
    (hi : Integrable F angle) {h : ℝ} (hh : |h| ≤ 1) :
    Integrable (fun a => ∫ t in Set.Ioc (0:ℝ) 1, F (a+t*h)) angle ∧
    (∫ a, ∫ t in Set.Ioc (0:ℝ) 1, F (a+t*h) ∂volume ∂angle) ≤ 3 * ∫ a, F a ∂angle := by
  let P (t a : ℝ) := F (a+t*h)
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hν : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff]
    simp [ν]
  have ht : ∀ᵐ t ∂ν, |t*h| ≤ 1 := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t hmem
    rw [abs_mul,abs_of_pos hmem.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hmem.2).trans hh
  have hp : Continuous (Function.uncurry P) := by unfold Function.uncurry P; fun_prop
  have hi' : Integrable (Function.uncurry P) (ν.prod angle) := by
    rw [integrable_prod_iff hp.aestronglyMeasurable]
    constructor
    · exact ht.mono fun t hth => integrable_shift hi hth
    · have hm : AEStronglyMeasurable (fun t => ∫ a, ‖P t a‖ ∂angle) ν :=
        (hp.norm.stronglyMeasurable.integral_prod_right' (ν := angle)).aestronglyMeasurable
      apply Integrable.of_bound hm (3 * ∫ a, F a ∂angle)
      filter_upwards [ht] with t hth
      simp only [P,norm_of_nonneg (hn _),norm_of_nonneg (integral_nonneg fun _ => hn _)]
      exact angle_shift_le hi hn hth
  refine ⟨hi'.integral_prod_right, ?_⟩
  change (∫ a, ∫ t, P t a ∂ν ∂angle) ≤ _
  rw [← integral_integral_swap hi']
  have hm := integral_mono_ae hi'.integral_prod_left
    (integrable_const (μ := ν) (3 * ∫ a, F a ∂angle))
    (ht.mono fun _ hth => angle_shift_le hi hn hth)
  simpa using hm

/-- Integrated translation bound for the Laplace weight. The derivative
needs only weighted square integrability, with no global supremum bound. -/
theorem angular_derivative {f g : ℝ → Matrix K K ℂ} (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) (hi : Integrable (fun a => hsSq (g a)) angle)
    {h : ℝ} (hh : |h| ≤ 1) :
    Integrable (fun a => hsSq (f (a+h)-f a)) angle ∧
    (∫ a, hsSq (f (a+h)-f a) ∂angle) ≤ 3*h^2 * ∫ a, hsSq (g a) ∂angle := by
  obtain ⟨hi',hp⟩ := shift_integral (hs_continuous.comp hg) (fun _ => hsSq_nonneg _) hi hh
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hx : Integrable (fun a => hsSq (f (a+h)-f a)) angle := by
    refine (hi'.const_mul (h^2)).mono'
      (hs_continuous.comp (by fun_prop)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun a => by
      rw [norm_of_nonneg (hsSq_nonneg _)]
      exact segment hg hd a h
  refine ⟨hx,?_⟩
  refine (integral_mono hx (hi'.const_mul (h^2))
    (fun a => segment hg hd a h)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by simp only [Function.comp_apply]; ring)

end Mbl.Counting.Power
