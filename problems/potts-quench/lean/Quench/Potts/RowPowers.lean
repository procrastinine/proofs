module

public import Quench.Potts.CubicPowers

/-!
# Uniform comparison of the thermal and isotropic eigenvalues
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Cubic

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n k : ℕ} {l : ℝ}
  {P : Bulk l} (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)

/-- A real scale at all levels, including zero eigenvalues of the paired row. -/
def RowLine.attenuation (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)
    (l : ℝ) := min (L.gap Ω l) (1-L.square Ω l)

namespace Calibrated

variable (D : Calibrated C P)
include D

theorem attenuation_nonneg : 0 ≤ L.attenuation Ω l :=
  le_min (L.gap_nonneg Ω D.ang D.acute) (sub_nonneg.mpr (L.square_le_one Ω D.ang D.acute))

theorem weighted_power (hn : 0 < n) (hk : 1 ≤ k) :
    |L.square Ω l ^ k - exp (-(k*L.gap Ω l))| ≤
      powerConstant * k * max (1/(n:ℝ)) (L.attenuation Ω l)^3 * exp (-(k*L.attenuation Ω l)) := by
  refine weighted hk (L.square_nonneg Ω l) (min_le_right _ _) (min_le_left _ _)
    (le_trans (D.attenuation_nonneg L Ω) (le_max_right _ _)) ?_
  intro hr
  exact D.dispersion L Ω hn (le_max_left _ _) hr (min_le_iff.mp (le_max_right _ _))

theorem power_bound (hn : 0 < n) (hk : 1 ≤ k) :
    |L.square Ω l ^ k - exp (-(k*L.gap Ω l))| ≤
      powerConstant * (27/(k:ℝ)^2 + k*(1/(n:ℝ))^3) := by
  have ht : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  refine (D.weighted_power L Ω hn hk).trans ?_
  rw [mul_assoc powerConstant, mul_assoc powerConstant]
  exact mul_le_mul_of_nonneg_left (envelope ht (D.attenuation_nonneg L Ω) (by positivity))
    powerConstant_pos.le

end Calibrated

namespace Cubic

def aspect (a b : ℝ) := powerConstant * (27/a^2 + b)

theorem aspect_bound {a b : ℝ} (hn : 0 < n) (ha : 0 < a)
    (h₁ : a*n ≤ k) (h₂ : (k:ℝ) ≤ b*n) :
    powerConstant * (27/(k:ℝ)^2 + k*(1/(n:ℝ))^3) ≤ aspect a b / (n:ℝ)^2 := by
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 27)
    (by positivity) (pow_le_pow_left₀ (by positivity) h₁ 2)
  refine (mul_le_mul_of_nonneg_left (add_le_add he
    (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (1/(n:ℝ))^3 by positivity))) powerConstant_pos.le).trans_eq ?_
  unfold aspect
  field_simp

end Cubic

end Quench.Potts
end
