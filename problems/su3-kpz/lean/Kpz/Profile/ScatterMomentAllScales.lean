import Kpz.Profile.ScatterMomentCurve
import Kpz.Profile.ScatterMomentOptimizer

/-!
# A square-root test at all scales

Opposite rapidities of half the row width give a lower bound
whose numerator has the critical power for both small and moderate
values of the parameter. The constants are independent of the
number of colours.
-/

noncomputable section

open Matrix Real MeasureTheory
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

theorem StrongLimit.frequency_square_root (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (β : ℝ) :
    1+(3/5)*|β|^(4/3:ℝ)/(1+|β|^(4/3:ℝ)/4) ≤ ∫ x, Real.sqrt (1+β^2*x^2) ∂μ := by
  let α := |β|^(1/3:ℝ)
  by_cases hb : β = 0
  · simp [hb,Real.zero_rpow (show (4/3:ℝ) ≠ 0 by norm_num)]
  have ha : 0 < α := Real.rpow_pos_of_pos (abs_pos.mpr hb) _
  have he : α^4 = |β|^(4/3:ℝ) := by
    unfold α
    rw [←Real.rpow_mul_natCast (abs_nonneg _)]
    norm_num
  have hf : |β| * α = α^4 := by
    rw [he,mul_comm]
    unfold α
    rw [←Real.rpow_add_one (abs_pos.mpr hb).ne']
    norm_num
  have h := H.frequency_mixed_test hd hq h₀ ht hμ (by omega : 1 ≤ d/2) (by omega)
    (by norm_num : (0:ℝ) ≤ 1/2) ha (abs_nonneg β)
  have hl : 1/5 ≤ lossRatio (varianceRatio d (d/2)) (1/2) :=
    le_trans (by norm_num [lossRatio]) (lossRatio_mono (by norm_num) (varianceRatio_half hd) (1/2))
  simp only [sq_abs] at h
  refine le_trans ?_ h
  rw [←he]
  rw [show 4*|β| * (1/2)*α/((1/2)^2+1/4)-2*((1/2)^2+1/4)*α^4 = 3*α^4 by
    linear_combination 4*hf]
  rw [show 1+α^4*((1/2)^2+1/4)^2 = 1+α^4/4 by ring]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  linear_combination 3*α^4*hl

end Kpz.Profile
