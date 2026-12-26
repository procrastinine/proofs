import Kpz.Setting.FrameRate

/-!
# Comparing the open and infinite evolutions

For an observable at the origin, the evolution in the box `[-n, n]` and the evolution on the infinite
chain differ by an amount that is exponentially small in `n` for `n` larger than a constant times the
time (`Kpz.Setting.Bond.norm_UΛ_sub_U_le`). The estimate is used here for overlaps with a second
observable, uniformly in that observable.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace Kpz.Setting.Bond

variable {d : ℕ} [NeZero d] (B : Bond d) {n : ℕ}

/-- Open-chain approximation at a fixed time, uniform in the test observable.
The initial observable is supported at the origin. -/
theorem open_pair_error {v : Hs d} (w : Hs d) (hv : v ∈ HL (Iv 0 1)) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪w, B.UΛ (-(n:ℤ)) (2*n+1) t v⟫_ℂ - ⟪w, B.U t v⟫_ℂ‖ ≤
      ‖w‖ * (16 * (n+1 : ℝ) * B.M * (‖v‖ * exp (32*B.M*t - n))) * t := by
  have h := B.norm_UΛ_sub_U_le (b := -(n:ℤ)) (L := 2*n+1) hv hn (by omega) (by push_cast; omega) ht
  rw [← inner_sub_right, mul_assoc]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (norm_nonneg w))
  push_cast
  ring

end Kpz.Setting.Bond
