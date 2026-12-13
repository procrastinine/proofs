module

public import Mbl.Counting.PowerDecay
public import Mbl.Counting.ScaleDecaySchmidt

/-!
# A power bound on the mean largest Schmidt weight

Use the transfer probability at radius twice T to the power c/4.
A bound of order (1+R²) T⁻ᶜ gives a mean Schmidt weight of order
T to the power −c/4, plus a term linear in time and mean residual.
All bounds apply to arbitrary orthonormal bases.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.PowerDecay

open Real Matrix Mbl.Counting.EnergySchmidt
open scoped Matrix.Norms.L2Operator

variable {B c A T L a d : ℝ}

/-- No spacing hypothesis or bound on the residuals is needed. -/
theorem at_scale (ha : 0 ≤ A) (hc : 0 ≤ c) (hT : 0 < T) (hL : 1 ≤ L)
    (X : Box B) (ht : ∀ R : ℝ, 1 ≤ R → X.toQuasimodeBox.p T R ≤
      (1+R^2) * (A * L^(-c)))
    {U : Matrix (X.L × X.R) (X.L × X.R) ℂ}
    (hu : U ∈ unitary (Matrix (X.L × X.R) (X.L × X.R) ℂ))
    (E : X.L × X.R → ℝ) :
    meanWeight U ≤ (√(10*A) + 2*B) * L^(-(c/4)) + (T/4 + 2)*meanResidual X.H U E := by
  let η := meanResidual X.H U E
  let z := log L * (c/4)
  have hl₀ := zero_lt_one.trans_le hL
  have hz : 0 ≤ z := mul_nonneg (log_nonneg hL) (by positivity)
  have he : 0 ≤ η := div_nonneg
    (Finset.sum_nonneg fun _ _ => Mbl.Probability.Packet.size_nonneg _) (by positivity)
  have hp : X.toQuasimodeBox.p T (2*exp z) ≤
      (1+(2*exp z)^2) * (A * exp (-(4*z))) := by
    have he' : exp (-(4*z)) = L^(-c) := by
      rw [rpow_def_of_pos hl₀, show -(4*z) = log L * (-c) by unfold z; ring]
    rw [he']
    exact ht (2*exp z) (by linarith [one_le_exp hz])
  have h := ScaleDecay.mean_of_transfer (B := B+η-1) (W := meanWeight U) (η := η) (T := T)
    ha hz hp (fun r hr => by
      rw [show 1+(B+η-1) = B+η by ring]
      exact mean_bound X.hH X.hp X.hq X.m X.n X.bound hu hT hr E)
  rw [rpow_def_of_pos hl₀, mul_neg]
  change meanWeight U ≤ (√(10*A) + 2*B) * exp (-z) + (T/4 + 2)*η
  have hx : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  linarith only [h,mul_le_of_le_one_right he hx]

/-- Measuring length directly in units of time. -/
theorem schmidt (ha : 0 ≤ A) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (X : Box B) (ht : ∀ R : ℝ, 1 ≤ R → X.toQuasimodeBox.p T R ≤
      (1+R^2) * (A * T^(-c)))
    {U : Matrix (X.L × X.R) (X.L × X.R) ℂ}
    (hu : U ∈ unitary (Matrix (X.L × X.R) (X.L × X.R) ℂ))
    (E : X.L × X.R → ℝ) :
    meanWeight U ≤ (√(10*A) + 2*B) * T^(-(c/4)) + (T/4 + 2)*meanResidual X.H U E :=
  at_scale ha hc (zero_lt_one.trans_le hT) hT X ht hu E

/-- The same exponent holds in the length of the interval when time
and length are comparable. -/
theorem length (hA : 0 ≤ A) (hc : 0 ≤ c) (hL : 1 ≤ L)
    (ha : 0 < a) (hT : 1 ≤ T) (hl : a*L ≤ T) (hu : T ≤ d*L)
    (X : Box B) (ht : ∀ R : ℝ, 1 ≤ R → X.toQuasimodeBox.p T R ≤
      (1+R^2) * (A * T^(-c)))
    {U : Matrix (X.L × X.R) (X.L × X.R) ℂ}
    (hU : U ∈ unitary (Matrix (X.L × X.R) (X.L × X.R) ℂ))
    (E : X.L × X.R → ℝ) :
    meanWeight U ≤ ((√(10*A) + 2*B) * a^(-(c/4))) * L^(-(c/4)) +
      (d/4 + 2)*L*meanResidual X.H U E := by
  have hL₀ : 0 < L := by linarith
  have hB := X.nonneg
  refine (schmidt hA hc hT X ht hU E).trans (add_le_add ?_ ?_)
  · rw [mul_assoc, ← mul_rpow ha.le hL₀.le]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) hl (neg_nonpos.mpr (by positivity))) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (Finset.sum_nonneg fun _ _ => Mbl.Probability.Packet.size_nonneg _) (by positivity))

end Mbl.Counting.PowerDecay
