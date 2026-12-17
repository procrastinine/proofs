import Kpz.ThermalPressure.RowImaginary
import Kpz.ThermalPressure.ProbeAxis

/-!
# A logarithmic bound for the angular derivative over a small spectral set
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

variable {f : ℂ → ℂ} {C : ℝ}
attribute [local irreducible] stripPhase pathDerivative

lemma square_exp {u : ℝ} (hu : 0 ≤ u) (hL : 1 ≤ L) :
    u^2 ≤ 2*(log L)^2 + (8/L)*exp u := by
  have hp : 0 < L := by linarith
  have he : u ≤ log L + 2 * exp ((u-log L)/2) := by
    linarith [Real.add_one_le_exp ((u-log L)/2)]
  have hh : exp ((u-log L)/2)^2 = exp u/L := by
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*((u-log L)/2) = u-log L by push_cast; ring,
      Real.exp_sub,Real.exp_log hp]
  have hl := pow_le_pow_left₀ hu he 2
  rw [show 8/L*exp u = 8*(exp u/L) by ring,←hh]
  nlinarith [sq_nonneg (log L - 2*exp ((u-log L)/2))]

def angleBudget (μ : Measure Ω) (B L : ℝ) :=
  2*(log L)^2*μ.real univ + (8/L)*(2*μ.real univ+B)

lemma imaginary_budget (h : PhaseEnergy μ F T B) (ht : 1/2 ≤ T) (hL : 1 ≤ L)
    (hz : |z.im| ≤ 1/4) :
    Integrable (fun w => |(stripPhase (F w) z).im|^2) μ ∧
    (∫ w, |(stripPhase (F w) z).im|^2 ∂μ) ≤ angleBudget μ B L := by
  obtain ⟨hi,hb⟩ := h.energy z (by linarith)
  have hc := (integrable_const (μ:=μ) (2*(log L)^2)).add
    (((integrable_const (μ:=μ) (2:ℝ)).add hi).const_mul (8/L))
  have hp : 0 ≤ 8/L := div_nonneg (by norm_num) (by linarith)
  have hs : z ∈ strip := by change |z.im| < 1/2; linarith
  have he (w) : |(stripPhase (F w) z).im|^2 ≤
      2*(log L)^2 + (8/L)*(2+Angle.energy (F w z) (F w (conj z))) :=
    (square_exp (abs_nonneg _) hL).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left
        (exp_im ((h.phase w).exponential z hs) ((h.phase w).reflection z hs)) hp))
  have hm : Measurable (fun w => |(stripPhase (F w) z).im|) := ((lift_measurable h.measurable).comp measurable_prodMk_right).im.abs
  have hj : Integrable (fun w => |(stripPhase (F w) z).im|^2) μ :=
    hc.mono' ((hm.pow_const 2).aestronglyMeasurable)
      (.of_forall fun w => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he w))
  refine ⟨hj,(integral_mono hj hc he).trans ?_⟩
  change (∫ w, 2*(log L)^2 + (8/L)*(2+Angle.energy (F w z) (F w (conj z))) ∂μ) ≤ _
  have hu : Integrable (fun w => 2+Angle.energy (F w z) (F w (conj z))) μ :=
    (integrable_const _).add hi
  rw [integral_add (integrable_const _) (hu.const_mul _),
    integral_const,integral_const_mul,integral_add (integrable_const _) hi,integral_const,
    smul_eq_mul,smul_eq_mul,mul_comm (μ.real _),mul_comm (μ.real _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hp)

lemma strip_disk {x : ℝ} {r : ℝ} (h : z ∈ closedBall (x : ℂ) r) : |z.im| ≤ r := by
  have he := (Complex.abs_im_le_norm (z-x)).trans
    ((dist_eq_norm _ _).symm.trans_le (mem_closedBall.mp h))
  simpa using he

theorem short_slope (h : PhaseEnergy μ F T B) (hr : RegularRow μ F)
    (ht : 1/2 ≤ T) (hL : 1 ≤ L) (x : ℝ) :
    Integrable (fun w => ‖deriv (stripPhase (F w)) x‖^2) μ ∧
    (∫ w, ‖deriv (stripPhase (F w)) x‖^2 ∂μ) ≤ 64*angleBudget μ B L := by
  have he : closedBall (x:ℂ) (1/4) ⊆ strip := fun z hz =>
    lt_of_le_of_lt (strip_disk hz) (show (1/4:ℝ) < 1/2 by norm_num)
  have hb := derivative_square hr.lift (by norm_num) he
    (fun u hu => h.imaginary_budget ht hL (strip_disk (sphere_subset_closedBall hu)))
  have hh (w) : pathDerivative (stripPhase (F w)) x = deriv (stripPhase (F w)) x :=
    (hr.lift.eqOn w (strip_real _)).eq_of_nhds.symm
  simp only [hh,show (2/(1/4:ℝ))^2 = 64 by norm_num] at hb
  exact hb

end PhaseEnergy

end Kpz.ThermalPressure
