module

public import Quench.Rapidities.Quantitative
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The first moment of the derivative of the resolvent
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

namespace CriticalKernel
variable (g : CriticalKernel ξ K R m)

include g

theorem odd (x : ℝ) : deriv R (-x) = -deriv R x := by
  have h := deriv_comp_neg R x
  rw [show (fun x => R (-x)) = R from funext g.evenR] at h
  linarith

theorem derivative_mass : (∫ x, deriv R x) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (g.smooth x).hasDerivAt)
    g.derivative g.resolvent

theorem moment_tail (hx : 0 ≤ x) :
    ‖x * R x‖ ≤ ∫ s in Ioi x, ‖s * deriv R s‖ := by
  have ht : Tendsto R atTop (𝓝 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun s _ => (g.smooth s).hasDerivAt)
    g.derivative.integrableOn g.resolvent.integrableOn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
    (fun s _ => (g.smooth s).hasDerivAt) g.derivative.integrableOn ht
  rw [zero_sub] at he
  calc
    _ = ‖∫ s in Ioi x, x * deriv R s‖ := by
      rw [integral_const_mul,he,mul_neg,norm_neg]
    _ ≤ _ := (norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_on (g.derivative.const_mul x).norm.integrableOn
        g.moment.norm.integrableOn measurableSet_Ioi fun s hs => by
          have hxs := (mem_Ioi.mp hs).le
          rw [norm_mul,norm_mul,norm_of_nonneg hx,norm_of_nonneg (hx.trans hxs)]
          exact mul_le_mul_of_nonneg_right hxs (norm_nonneg _)

theorem moment_top : Tendsto (fun x => x * R x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun x => norm_nonneg _) ?_
    (tendsto_integral_Ioi_zero (f := fun s => ‖s * deriv R s‖) (μ := volume)
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  exact (eventually_ge_atTop 0).mono fun _ hx => g.moment_tail hx

theorem moment_bot : Tendsto (fun x => x * R x) atBot (𝓝 0) := by
  have ht := (g.moment_top.comp tendsto_neg_atBot_atTop).neg
  simpa only [Function.comp_def,g.evenR _,neg_mul,neg_neg,neg_zero] using ht

theorem moment_mass : (∫ s, s * deriv R s) = -m := by
  have hd (x : ℝ) : HasDerivAt (fun y => y * R y) (R x + x * deriv R x) x := by
    simpa only [one_mul] using (hasDerivAt_id' x).fun_mul (g.smooth x).hasDerivAt
  have he := integral_of_hasDerivAt_of_tendsto hd (g.resolvent.add g.moment)
    g.moment_bot g.moment_top
  rw [integral_add g.resolvent g.moment,g.mass] at he
  linarith

end CriticalKernel

end Quench.Bethe
end
