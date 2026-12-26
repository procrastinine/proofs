import Kpz.ThermalTransport.CurrentVariance

/-!
# Joint continuity of the variance kernel

The kernel in the variance of an integrated current is a parametric integral of a continuous function, hence continuous in the time and the frequency together.
-/

noncomputable section
open Real

namespace Kpz.ThermalTransport

/-- The kernels as jointly continuous functions of the time and the frequency. -/
lemma fejer_joint : Continuous fun x : ℝ × ℝ => fejer x.1 x.2 := by
  unfold fejer
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (x : ℝ × ℝ) s => 2*(x.1-s)*cos (x.2*s)) (by fun_prop) continuous_fst

end Kpz.ThermalTransport
