module

public import Quench.Rapidities.Kernel

/-!
# Symmetrization before the limit in length
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

def weightedDerivative (R D : ℝ → ℝ) (w : ℝ × ℝ) :=
  tau w.1 * (deriv R (w.1 - w.2) * D w.2)

def oneMark (J : ℝ × ℝ → ℝ) (D : ℝ → ℝ) :=
  ∫ w, J w * D w.2 ∂volume.prod volume

def twoMarks (J : ℝ × ℝ → ℝ) (D : ℝ → ℝ) :=
  ∫ w, J w * D w.2 * D w.1 ∂volume.prod volume

namespace CriticalKernel

variable (g : CriticalKernel ξ K R m) {D : ℝ → ℝ}

include g

theorem weightedDerivative_integrable (hd : Integrable D) :
    Integrable (weightedDerivative R D) (volume.prod volume) := by
  have hi := (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
    (g.derivative.mul_prod hd)
  exact hi.bdd_mul (tau_continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (.of_forall fun _ => tau_bound _)

/-- The other term in the weight difference has zero integral, by integrating
out the unmarked coordinate. No decay estimate for the convoluted phase is
needed uniformly in the system size. -/
theorem one_mark (hd : Integrable D) :
    oneMark (kernel R) D = ∫ w, weightedDerivative R D w ∂volume.prod volume := by
  let T (w : ℝ × ℝ) := tau w.2 * (deriv R (w.1 - w.2) * D w.2)
  have ht : Integrable T (volume.prod volume) :=
    ((measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
      (g.derivative.mul_prod hd)).bdd_mul
        (tau_continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (.of_forall fun _ => tau_bound _)
  have he (w : ℝ × ℝ) : kernel R w * D w.2 = weightedDerivative R D w - T w := by
    unfold kernel weightedDerivative T
    ring
  have hz (y : ℝ) : (∫ x, T (x,y)) = 0 := by
    simp only [T,integral_const_mul,integral_mul_const,integral_sub_right_eq_self,
      g.derivative_mass,zero_mul,mul_zero]
  unfold oneMark
  simp_rw [he]
  rw [integral_sub (g.weightedDerivative_integrable hd) ht,integral_prod_symm _ ht]
  simp [hz]

theorem two_marks (hd : Integrable D) (hm : Measurable D) (h₁ : ∀ x, ‖D x‖ ≤ 1) :
    twoMarks (kernel R) D / 2 = ∫ w, weightedDerivative R D w * D w.1 ∂volume.prod volume := by
  let T (w : ℝ × ℝ) := weightedDerivative R D w * D w.1
  have ht : Integrable T (volume.prod volume) := (g.weightedDerivative_integrable hd).mul_bdd
    (hm.comp measurable_fst).aestronglyMeasurable (.of_forall fun _ => h₁ _)
  have he (w : ℝ × ℝ) : kernel R w * D w.2 * D w.1 = T w + T w.swap := by
    have ho : deriv R (w.2 - w.1) = -deriv R (w.1 - w.2) := by
      rw [← neg_sub,g.odd]
    simp only [kernel,T,weightedDerivative,Prod.fst_swap,Prod.snd_swap,ho]
    ring
  unfold twoMarks
  simp_rw [he]
  have hs : Integrable (fun w => T w.swap) (volume.prod volume) := ht.swap
  rw [integral_add ht hs,integral_prod_swap]
  unfold T
  ring

theorem symmetrize (h : Filled ξ K R u z c) (hc : |c| ≤ 1/2) :
    (∫ x, tau x * (remainder R (discrepancy u z) x * deviation u z c x)) =
      twoMarks (kernel R) (discrepancy u z)/2 - c*oneMark (kernel R) (discrepancy u z) := by
  have hi := g.weightedDerivative_integrable h.tail
  have hj : Integrable (fun w => weightedDerivative R (discrepancy u z) w *
      discrepancy u z w.1) (volume.prod volume) := hi.mul_bdd
    (h.measurable_D.comp measurable_fst).aestronglyMeasurable (.of_forall fun _ => h.bound_D hc _)
  rw [g.one_mark h.tail,g.two_marks h.tail h.measurable_D (h.bound_D hc),
    integral_prod _ hj,integral_prod _ hi,← integral_const_mul,
    ← integral_sub hj.integral_prod_left (hi.integral_prod_left.const_mul _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [weightedDerivative,integral_mul_const,integral_const_mul,remainder,deviation]
  ring

end CriticalKernel

end Quench.Bethe
end
