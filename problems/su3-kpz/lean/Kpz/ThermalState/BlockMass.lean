import Kpz.ThermalState.MarkMoment
import Kpz.ThermalState.BlockTilt

/-!
# Exponential trace estimate for an uncut positive block

The ratio of the block trace to the free partition function is
the probability of a length n+1 block divided by the probability of
a renewal at n+1. The numerator decreases exponentially, and the
denominator is bounded away from zero.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

variable {d : ℕ} [NeZero d] (η : Kpz.Setting.Bond d) (β : ℝ)

theorem mass_ratio (S : Scale (Z η β)) (n : ℕ) :
    mass η β n / Z η β (n+1) = (law η β S).w n / (law η β S).u (n+1) := by
  change _ = (activity η β * mass η β n / S.Λ^(n+1)) /
    (activity η β * Z η β (n+1) / S.Λ^(n+1))
  rw [div_div_div_cancel_right₀ (pow_pos S.growth _).ne',
    mul_div_mul_left _ _ (activity_pos η β).ne']

theorem mass_decay :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n,
      mass η β n ≤ C * Real.exp (-c * ((n+1:ℕ):ℝ)) * Z η β (n+1) := by
  obtain ⟨S⟩ := scale_exists η β
  obtain ⟨a,r,ha,hr,hr',h⟩ := (law η β S).geometric
  obtain ⟨b,hb,hu⟩ := (law η β S).lower
  refine ⟨-Real.log r, a/b, neg_pos.mpr (Real.log_neg hr hr'), div_pos ha hb, fun n => ?_⟩
  rw [← div_le_iff₀ (Z_pos η β _), mass_ratio η β S n, neg_neg, mul_comm (Real.log r),
    Real.exp_nat_mul, Real.exp_log hr, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (h _) ((law η β S).upos _).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg ha.le (pow_nonneg hr.le _)) hb (hu _))

end Kpz.ThermalState.Block
