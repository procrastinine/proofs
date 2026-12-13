module

public import Squeezing.ProductEnergyEvent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Integrating tails with the measure $2t\,dt$

For finite laws we sum the truncated intervals explicitly. The
exponential remainder integrates to $2/r^2$ at rate $r$.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Moment

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {r : ℝ}

abbrev positiveLine := volume.restrict (Ioi (0:ℝ))

def weighted (f : ℝ → ℝ) (t : ℝ) := 2*t*f t

def tail (p x : ι → ℝ) (t : ℝ) := ∑ i, if t < x i then p i else 0

def segment (p x : ℝ) := (Iio x).indicator (fun t => 2*t*p)

theorem segment_integrable (p x : ℝ) : Integrable (segment p x) positiveLine := by
  rw [segment,integrable_indicator_iff measurableSet_Iio,IntegrableOn,positiveLine,
    Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi]
  exact ((show Continuous (fun t => 2*t*p) by fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem segment_integral (p x : ℝ) : ∫ t, segment p x t ∂positiveLine = p*(max x 0)^2 := by
  rw [segment,integral_indicator measurableSet_Iio,positiveLine,
    Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi]
  rcases le_total x 0 with hx|hx
  · rw [Ioo_eq_empty_of_le hx,max_eq_right hx]
    simp
  rw [max_eq_left hx,restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
  ring

theorem tail_eq (p x : ι → ℝ) :
    weighted (tail p x) = fun t => ∑ i, segment (p i) (x i) t := by
  funext t
  rw [weighted,tail,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [segment,indicator,Iio,mem_ofPred_eq,mul_ite,mul_zero]

theorem tail_integrable (p x : ι → ℝ) : Integrable (weighted (tail p x)) positiveLine := by
  rw [tail_eq]
  exact integrable_finsetSum _ (fun i _ => segment_integrable _ _)

theorem tail_integral (p x : ι → ℝ) :
    ∫ t, weighted (tail p x) t ∂positiveLine = ∑ i, p i * (max (x i) 0)^2 := by
  rw [tail_eq,integral_finsetSum _ (fun i _ => segment_integrable _ _)]
  simp only [segment_integral]

theorem tail_bound {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) :
    ∫ t, weighted (tail p x) t ∂positiveLine ≤ ∑ i, p i*(x i)^2 := by
  rw [tail_integral]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp _)
  by_cases h : x i ≤ 0
  · rw [max_eq_right h]
    simpa using sq_nonneg (x i)
  rw [max_eq_left (le_of_not_ge h)]

theorem tail_exact (p : ι → ℝ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∫ t, weighted (tail p x) t ∂positiveLine = ∑ i, p i*(x i)^2 := by
  simp only [tail_integral,max_eq_left (hx _)]

theorem tail_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) (t : ℝ) :
    0 ≤ tail p x t := by
  refine Finset.sum_nonneg fun i _ => ?_
  split <;> [exact hp i;exact le_rfl]

theorem gamma_integral (hr : 0 < r) :
    ∫ t, t * Real.exp (-(r*t)) ∂positiveLine = 1/r^2 := by
  have h : Real.Gamma 2 = 1 := by simp
  have hu := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2) hr
  rw [h,mul_one,show (2:ℝ)-1 = 1 by norm_num] at hu
  norm_num at hu
  rw [one_div]
  exact hu

def decay (m r t : ℝ) := m * Real.exp (-(r*t))

theorem decay_eq (m r : ℝ) :
    weighted (decay m r) = fun t => 2*m*(t*Real.exp (-(r*t))) := by
  funext t
  rw [weighted,decay]
  ring

theorem decay_integrable (m : ℝ) (hr : 0 < r) :
    Integrable (weighted (decay m r)) positiveLine := by
  rw [decay_eq]
  apply Integrable.const_mul
  by_contra h
  have he := gamma_integral hr
  rw [integral_undef h] at he
  exact (by positivity : 0 < 1/r^2).ne he

theorem decay_integral (m : ℝ) (hr : 0 < r) :
    ∫ t, weighted (decay m r) t ∂positiveLine = 2*m/r^2 := by
  rw [decay_eq,integral_const_mul,gamma_integral hr]
  ring

end Squeezing.ProductEnergy.Moment
