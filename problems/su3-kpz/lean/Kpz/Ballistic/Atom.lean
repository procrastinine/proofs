import Kpz.Ballistic.Scale

/-!
# The zero-frequency limit for the current response

After division by the time scale the response kernel is bounded by
one. Its pointwise limit detects precisely the atom at zero.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open MeasureTheory Set

lemma response_limit (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ => (∫ ω, t/(1+t^2*ω^2) ∂μ)/t) atTop (𝓝 (μ.real {0})) := by
  have h : Tendsto (fun t : ℝ => ∫ ω, 1/(1+t^2*ω^2) ∂μ) atTop
      (𝓝 (∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (.of_forall fun t => (show Measurable (fun ω : ℝ => 1/(1+t^2*ω^2)) by fun_prop).aestronglyMeasurable) (.of_forall fun t => .of_forall fun ω => ?_)
      (integrable_const _) (.of_forall fun ω => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self zero_le_one (by nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ω)])
    by_cases hw : ω = 0
    · subst ω
      simp
    rw [indicator_of_notMem (show ω ∉ ({0} : Set ℝ) from hw)]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun t : ℝ => le_add_of_nonneg_left zero_le_one)
        ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_mul_const (sq_pos_of_ne_zero hw)))
  rw [integral_indicator (measurableSet_singleton (0:ℝ)),setIntegral_const,smul_eq_mul,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  field_simp

def amplitude (X : Spectrum) (t : ℝ) := Real.sqrt (t*(X.diffusivity t + 1))

lemma amplitude_limit (X : Spectrum) (h : (X.I 0).real {0} = 0) :
    Tendsto (fun t => amplitude X t / t) atTop (𝓝 0) := by
  have hx : Tendsto (fun t => X.diffusivity t / t) atTop (𝓝 0) :=
    h ▸ response_limit (X.I 0)
  have he := (hx.add (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop tendsto_id)).sqrt
  rw [add_zero,Real.sqrt_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hd := X.diffusivity_nonneg ht
  change Real.sqrt (X.diffusivity t / t + 1 / t) = _
  rw [amplitude,← add_div,show (X.diffusivity t + 1)/t =
    (t*(X.diffusivity t+1))/t^2 by field_simp, Real.sqrt_div (by positivity),Real.sqrt_sq ht.le]

end Kpz.Ballistic
