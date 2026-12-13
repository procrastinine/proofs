module

public import Quench.Rapidities.Moment
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Translation differences of the logarithmic derivative
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

@[fun_prop] theorem pulse_continuous : Continuous pulse := by
  unfold pulse
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

theorem pulse_rectangle (a b : ℝ) :
    Integrable (fun w : ℝ × ℝ => pulse (w.1 + w.2))
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
  have hm : Measurable (fun w : ℝ × ℝ => pulse (w.1 + w.2)) := by fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨.of_forall (fun t => pulse_integrable.comp_add_left t),?_⟩
  have he (t : ℝ) : (∫ y, ‖pulse (t+y)‖) = ∫ y, ‖pulse y‖ :=
    integral_add_left_eq_self (fun y => ‖pulse y‖) t
  simp_rw [he]
  exact integrableOn_const (by simp)

theorem tau_translate_of_le (hab : a ≤ b) :
    Integrable (fun y => tau (b+y) - tau (a+y)) ∧
    (∫ y, tau (b+y) - tau (a+y)) = 2*(b-a) := by
  have he (y : ℝ) : tau (b+y) - tau (a+y) = ∫ t in Set.Ioc a b, pulse (t+y) := by
    rw [← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (tau_deriv (t+y)).comp_add_const t y)
      (pulse_integrable.comp_add_right y).intervalIntegrable).symm
  simp_rw [he]
  refine ⟨(pulse_rectangle a b).integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := fun t y => pulse (t+y)) (pulse_rectangle a b)]
  simp_rw [integral_add_left_eq_self pulse,pulse_mass]
  rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem tau_translate (s : ℝ) :
    Integrable (fun y => tau (s+y) - tau y) ∧
    (∫ y, tau (s+y) - tau y) = 2*s := by
  rcases le_total 0 s with h|h
  · simpa only [zero_add,sub_zero] using tau_translate_of_le h
  obtain ⟨hi,he⟩ := tau_translate_of_le h
  simp only [zero_add,zero_sub] at hi he
  have ht (y : ℝ) : tau (s+y) - tau y = -(tau y - tau (s+y)) := (neg_sub _ _).symm
  simp_rw [ht]
  exact ⟨hi.neg,by rw [integral_neg,he];ring⟩

theorem tau_variation (s : ℝ) : (∫ y, ‖tau (s+y) - tau y‖) = 2 * ‖s‖ := by
  rcases le_total 0 s with h|h
  · have he (y : ℝ) := norm_of_nonneg (sub_nonneg.mpr (tau_strict.monotone
      (le_add_of_nonneg_left h : y ≤ s+y)))
    simp_rw [he,(tau_translate s).2,norm_of_nonneg h]
  have he (y : ℝ) := norm_of_nonpos (sub_nonpos.mpr (tau_strict.monotone
    (add_le_of_nonpos_left h : s+y ≤ y)))
  simp_rw [he,integral_neg,(tau_translate s).2,norm_of_nonpos h,mul_neg]

end Quench.Bethe
end
