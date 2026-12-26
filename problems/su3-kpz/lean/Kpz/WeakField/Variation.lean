import Kpz.WeakField.Cumulant

/-!
# A uniform remainder for the change of an overlap

Centering the conserved test and the current at the starting value
of the field separates a single Gibbs mean from the product of two
differences of means. Both remainders are quadratic in the increment.
A polynomial cost in the length suffices for geometric convergence.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

variable {d n : ℕ} [NeZero d] {H Q X J : Obs d n}
    (β : ℝ) (hh : Hᴴ = H) (hq : Qᴴ = Q) (hc : Commute H Q)

lemma change_centers {U W : Obs d n} (hu : Uᴴ = U) (X J : Obs d n) :
    connected U 1 X J =
      gibbs U 1 (centered W 1 X * centered W 1 J) -
      (gibbs U 1 X - gibbs W 1 X) * (gibbs U 1 J - gibbs W 1 J) := by
  rw [← shift_pair hu 1 X J (gibbs W 1 X) (gibbs W 1 J),connected,centered,centered]
  simp only [gibbs_sub,gibbs_smul,gibbs_one _ _ hu,mul_one]

include hh hq hc in
lemma pair_change (X J : Obs d n) {L : ℝ} (hL : 1 ≤ |L|) (s : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let U := tilt H β Q (s+t)
    let W := tilt H β Q s
    let A := centered W 1 X * centered W 1 J
    |(gibbs U 1 A).re/L - (gibbs W 1 A).re/L -
      t * (-(connected W 1 Q A).re/L)| ≤ 24 * ‖Q‖^2 * ‖X‖ * ‖J‖ * t^2 := by
  intro U W A
  have hw : Wᴴ = W := tilt_herm hh hq β s
  have ha : ‖A‖ ≤ 2 * ‖X‖ * (2 * ‖J‖) := by
    refine (norm_mul_le (centered W 1 X) (centered W 1 J)).trans ?_
    exact mul_le_mul (norm_centered_le W 1 hw X) (norm_centered_le W 1 hw J)
      (norm_nonneg _) (by positivity)
  refine (tilt_remainder β hh hq hc A hL s ht).trans ?_
  calc
    _ ≤ 6 * ‖Q‖^2 * (2 * ‖X‖ * (2 * ‖J‖)) * t^2 := by gcongr
    _ = _ := by ring

include hh hq hc in
lemma product_change_bound (X J : Obs d n) {L : ℝ} (hL : 1 ≤ |L|) (s : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let U := tilt H β Q (s+t)
    let W := tilt H β Q s
    let f := fun Y => gibbs U 1 Y - gibbs W 1 Y
    |(f X * f J).re/L| ≤ 4 * ‖Q‖^2 * ‖X‖ * ‖J‖ * t^2 := by
  intro U W f
  have hb (Y : Obs d n) : ‖f Y‖ ≤ 2 * ‖Q‖ * ‖Y‖ * t := by
    have h := tilt_mean_difference β hh hq hc Y s (s+t)
    rw [add_sub_cancel_left,Real.norm_eq_abs,abs_of_pos ht] at h
    exact h
  rw [abs_div]
  refine (div_le_self (abs_nonneg _) hL).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  calc
    _ ≤ (2 * ‖Q‖ * ‖X‖ * t) * (2 * ‖Q‖ * ‖J‖ * t) := by gcongr <;> exact hb _
    _ = _ := by ring

include hh hq hc in
theorem signal_remainder (X J : Obs d n) {L : ℝ} (hL : 1 ≤ |L|) (s : ℝ)
    {t : ℝ} (ht : 0 < t) :
    |signal H Q X J β L (s+t) - signal H Q X J β L s -
      t * deriv (signal H Q X J β L) s| ≤ 28 * ‖Q‖^2 * ‖X‖ * ‖J‖ * t^2 := by
  let U := tilt H β Q (s+t)
  let W := tilt H β Q s
  have hu : Uᴴ = U := tilt_herm hh hq β _
  have hw : Wᴴ = W := tilt_herm hh hq β _
  let A := centered W 1 X * centered W 1 J
  let f (Y : Obs d n) := gibbs U 1 Y - gibbs W 1 Y
  have hm := pair_change β hh hq hc X J hL s ht
  have hp := product_change_bound β hh hq hc X J hL s ht
  have h3 : third W 1 Q X J = connected W 1 Q A := by
    rw [third,Matrix.mul_assoc,gibbs_centered_mul]
  rw [(signal_derivative hh hq hc X J β L s).deriv,h3]
  change |(connected U 1 X J).re/L - (connected W 1 X J).re/L -
    t * (-(connected W 1 Q A).re/L)| ≤ _
  have he : connected U 1 X J = gibbs U 1 A - f X * f J := change_centers (W:=W) hu X J
  have hs : connected W 1 X J = gibbs W 1 A := (center_pair hw _ _ _).symm
  rw [he,hs,Complex.sub_re,sub_div,sub_right_comm _ ((f X * f J).re / L),sub_right_comm _ ((f X * f J).re / L)]
  exact (abs_sub _ _).trans ((add_le_add hm hp).trans_eq (by ring))

end Kpz.WeakField
