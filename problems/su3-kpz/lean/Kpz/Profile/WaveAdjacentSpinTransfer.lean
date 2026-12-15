module

public import Kpz.Profile.WaveAdjacentSpinError

/-!
# Passing from one common measurement to the limiting height

Keep the starting colour d and the step exponent r fixed. For every
larger n the same measurement W approximates the height at n. Passing
to the limit on one side and using the estimate at d on the other
side gives a comparison in which W no longer occurs.
-/

@[expose] public section

noncomputable section

open Real Filter
open scoped Topology

namespace Kpz.Profile.Adjacent.Spin

variable {d : ℕ} {r W w : ℝ} {V : ℕ → ℝ}

/-- In the estimate for n colours the first three errors belong to the
fixed comparison step d^(-r). Only the two shorter scales depend on n. -/
def Transfer (d : ℕ) (r : ℝ) (V : ℕ → ℝ) (W : ℝ) : Prop :=
  ∀ n ≥ d, let A := 4 * phase₁ d r ^ 2 + 6 * phase₁ d r * phase₂ d r + 7 * (0.0000002 * zeta d)
           let B := phase₃ d r + 0.0000005 * zeta n
           |V n - W| ≤ delta n + A + 2*B*√(V n+delta n) + B^2

theorem Transfer.paired (h : Transfer d r V W) (hV : Tendsto V atTop (𝓝 w)) :
    Paired d r (V d) w := by
  have hz : Tendsto (fun n : ℕ => zeta n) atTop (𝓝 0) := by
    simpa only [zeta,Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/40 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul (100000:ℝ)
  have hδ : Tendsto (fun n : ℕ => delta n) atTop (𝓝 0) := by
    simpa only [delta,mul_zero] using hz.const_mul (0.0000021:ℝ)
  have hB := (hz.const_mul (0.0000005:ℝ)).const_add (phase₃ d r)
  rw [mul_zero,add_zero] at hB
  let A := 4 * phase₁ d r ^ 2 + 6 * phase₁ d r * phase₂ d r + 7 * (0.0000002 * zeta d)
  have hlim := le_of_tendsto_of_tendsto (hV.sub_const W).abs
    (((hδ.add_const A).add ((hB.const_mul 2).mul (hV.add hδ).sqrt)).add (hB.pow 2))
    ((eventually_ge_atTop d).mono h)
  rw [add_zero,zero_add,abs_sub_comm w W] at hlim
  unfold Paired offset phase
  unfold A at hlim
  linarith only [abs_sub_le (V d) W w, h d le_rfl, hlim]

end Kpz.Profile.Adjacent.Spin
