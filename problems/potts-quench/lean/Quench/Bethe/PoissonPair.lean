module

public import Quench.Bethe.RealPair

/-!
# Fourier transform of the Poisson kernel
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


open FourierTransform

def exponentialDual (a u : ℝ) := exp (-a*(2*π*|u|))

variable {a : ℝ}

theorem exponentialDual_integrable (ha : 0 < a) : Integrable (exponentialDual a) := by
  have ht : IntegrableOn (exponentialDual a) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (show -a*(2*π) < 0 by
      exact mul_neg_of_neg_of_pos (by linarith) (by positivity)) 0).congr_fun _ measurableSet_Ioi
    intro u hu
    simp only [exponentialDual,abs_of_pos (mem_Ioi.mp hu),mul_assoc]
  have hb : IntegrableOn (exponentialDual a) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic (show 0 < a*(2*π) by positivity) 0).congr_fun _ measurableSet_Iic
    intro u hu
    simp only [exponentialDual,abs_of_nonpos (mem_Iic.mp hu),mul_assoc,mul_neg,neg_mul,neg_neg]
  rw [← integrableOn_univ,← Set.union_compl_self (Ioi (0:ℝ)),compl_Ioi,integrableOn_union]
  exact ⟨ht,hb⟩

theorem rational_pair (ha : 0 < a) : RealPair (rational a) (exponentialDual a) := by
  have hi := exponentialDual_integrable ha
  have he : Function.Even (exponentialDual a) := fun x => by simp [exponentialDual]
  apply RealPair.flip (he := he) (hc := rational_continuous ha)
  refine ⟨hi,by unfold exponentialDual; fun_prop,rational_integrable ha,fun x => ?_⟩
  rw [even_cosine hi he]
  congr 1
  have ht : (∫ u in Ioi 0, cos (2*π*u*x) * exponentialDual a u) =
      ∫ u in Ioi 0, exp (-a * (2*π*u)) * cos (x*(2*π*u)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [exponentialDual]
    rw [abs_of_pos (mem_Ioi.mp hu),mul_comm _ x,mul_comm]
  rw [ht,integral_comp_mul_left_Ioi (fun t => exp (-a*t) * cos (x*t)) 0
    (show 0 < 2*π by positivity),mul_zero,smul_eq_mul,rational_cos_integral ha]
  field_simp

end Quench.Bethe
end
