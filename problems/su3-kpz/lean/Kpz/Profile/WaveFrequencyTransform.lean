import Kpz.Profile.WaveFrequencyDifference
import Kpz.Profile.WaveFrequencyKernel
import Kpz.Transport.MomentsHigh

/-!
# Time integrals of the higher difference kernels

At a nonzero frequency the integral of a higher difference kernel
against a power of the time is a power of the frequency. The exponent
is reduced by two, because the kernel contains the factor of the Ward
identity. This turns an absolute moment of a current spectrum into a
time integral.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

variable {n : ℕ} {p w : ℝ}

lemma differenceKernel_eq (hw : w ≠ 0) (n : ℕ) (t : ℝ) :
    differenceKernel n 1 t w = cosinePower n (w*t)/w^2 := by
  rw [differenceKernel,one_mul,kernT,ite_eq_right hw,cosinePower,pow_succ]
  ring

lemma differenceKernel_formula (hp : 0 < p) (hn : p < 2*((n:ℝ)+1)) (hw : w ≠ 0) :
    IntegrableOn (fun t => differenceKernel n 1 t w * weight p t) (Ioi 0) ∧
    (∫ t in Ioi 0, differenceKernel n 1 t w * weight p t) =
      |w|^(p-2) * cosineIntegral n p := by
  obtain ⟨hi,he⟩ := cosinePower_scaled hp hn hw
  simp_rw [differenceKernel_eq hw,div_mul_eq_mul_div₀]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,he,Real.rpow_sub (abs_pos.mpr hw),Real.rpow_two,sq_abs,div_mul_eq_mul_div₀]

end Frequency
end Kpz.Profile
