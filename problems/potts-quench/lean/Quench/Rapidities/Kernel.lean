module

public import Quench.Rapidities.Translation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Integrability and exact mass of the symmetrized kernel
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- Integrating `R'` against the weight difference removes the divergent
volume factor even when the staircase has a nonzero weak limit. -/
def kernel (R : ℝ → ℝ) (w : ℝ × ℝ) := (tau w.1 - tau w.2) * deriv R (w.1 - w.2)

def translated (R : ℝ → ℝ) (w : ℝ × ℝ) := (tau (w.1 + w.2) - tau w.2) * deriv R w.1

@[fun_prop] theorem translated_measurable (R : ℝ → ℝ) : Measurable (translated R) :=
  ((tau_continuous.measurable.comp (measurable_fst.add measurable_snd)).sub
    (tau_continuous.measurable.comp measurable_snd)).mul ((measurable_deriv R).comp measurable_fst)

theorem kernel_eq (R : ℝ → ℝ) :
    kernel R = translated R ∘ (fun w : ℝ × ℝ => (w.1 - w.2,w.2)) := by
  ext w
  simp [kernel,translated]

namespace CriticalKernel
variable (g : CriticalKernel ξ K R m)
include g

theorem translated_integrable : Integrable (translated R) (volume.prod volume) := by
  rw [integrable_prod_iff (translated_measurable R).aestronglyMeasurable]
  refine ⟨.of_forall (fun s => (tau_translate s).1.mul_const (deriv R s)),?_⟩
  have he (s : ℝ) : (∫ y, ‖translated R (s,y)‖) = 2 * ‖s * deriv R s‖ := by
    simp only [translated,norm_mul,integral_mul_const,tau_variation,mul_assoc]
  simp_rw [he]
  exact g.moment.norm.const_mul _

theorem kernel_integrable : Integrable (kernel R) (volume.prod volume) := by
  rw [kernel_eq]
  exact (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
    g.translated_integrable

theorem kernel_mass : (∫ w, kernel R w ∂volume.prod volume) = -2*m := by
  let h := measurePreserving_sub_prod (volume : Measure ℝ) volume
  have he (s : ℝ) : (∫ y, translated R (s,y)) = 2 * (s * deriv R s) := by
    simp only [translated,integral_mul_const,(tau_translate s).2,mul_assoc]
  rw [kernel_eq]
  unfold Function.comp
  rw [← integral_map h.measurable.aemeasurable (translated_measurable R).aestronglyMeasurable,
    h.map_eq,integral_prod _ g.translated_integrable]
  simp_rw [he]
  rw [integral_const_mul,g.moment_mass];ring

end CriticalKernel

end Quench.Bethe
end
