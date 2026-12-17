import Kpz.ThermalTransport.ChangeState

/-!
# Standard deviation in finite volume

For a complex observable A, we use the square root of the Gibbs
expectation of the centered product A* A. The Hilbert–Schmidt
realization gives a seminorm. Errors measured before centering are
therefore sufficient to control standard deviations.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (β : ℝ) (A B : Matrix ι ι ℂ)

def deviation := Real.sqrt (covariance H A A β).re

variable [Nonempty ι]

theorem deviation_eq (hH : Hᴴ = H) :
    deviation H β A =
      ‖Weighted.rep H β (centered H β A)‖ / Real.sqrt (partition H β).re := by
  rw [deviation,centered_pair H A A β hH,gibbs_norm_sq H _ β hH,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem deviation_le (hH : Hᴴ = H) :
    deviation H β A ≤ Real.sqrt (gibbs H β (Aᴴ * A)).re := by
  unfold deviation
  apply Real.sqrt_le_sqrt
  rw [gibbs_norm_sq H A β hH]
  exact Weighted.covariance_le H β A hH

theorem deviation_diff (hH : Hᴴ = H) :
    |deviation H β A - deviation H β B| ≤ deviation H β (A-B) := by
  have he : centered H β (A-B) = centered H β A - centered H β B := by
    rw [centered,centered,centered,gibbs_sub,sub_smul]
    abel
  rw [deviation_eq H β A hH,deviation_eq H β B hH,deviation_eq H β _ hH,he,map_sub,
    ← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)

theorem deviation_sum (hH : Hᴴ = H) :
    deviation H β (A+B) ≤ deviation H β A + deviation H β B := by
  have he : centered H β (A+B) = centered H β A + centered H β B := by
    rw [centered,centered,centered,gibbs_add,add_smul]
    abel
  rw [deviation_eq H β A hH,deviation_eq H β B hH,deviation_eq H β _ hH,he,map_add,
    ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem deviation_sub_comm (hH : Hᴴ = H) :
    deviation H β (A-B) = deviation H β (B-A) := by
  have he : centered H β (A-B) = -centered H β (B-A) := by
    rw [centered,centered,gibbs_sub,gibbs_sub,sub_smul,sub_smul]
    abel
  rw [deviation_eq H β _ hH,deviation_eq H β _ hH,he,map_neg,norm_neg]

end Kpz.ThermalTransport
