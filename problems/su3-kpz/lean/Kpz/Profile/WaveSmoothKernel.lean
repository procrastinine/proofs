import Kpz.Profile.JetSide

/-!
# A uniform second moment for both strip densities

When the fractional strip height is bounded below by one half,
the centred density and its first derivative admit the same
integrable majorant even after multiplication by a quadratic weight.
-/

noncomputable section

open Filter Topology Set MeasureTheory Real

namespace Kpz.Profile.Cut.Smear

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → ℝ → ℂ} {Z : Ω → ℂ} {g f : ℝ → ℝ} {L E a b x t : ℝ}


def envelope := 4*π*exp π

lemma envelope_pos : 0 < envelope := by unfold envelope; positivity

lemma density_weight (j : Fin 2) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    |Jet.Strip.density j t y| * exp |y| ≤ envelope * (1/(1+|y|)^2) := by
  have ht₀ : 0 < t := by linarith
  have h := Jet.Strip.density_weighted j ht₀ ht' (show |(0:ℝ)| ≤ 1 by norm_num) y
  rw [sub_zero] at h
  have hd : π/t/t ≤ 4*π := by
    rw [div_le_iff₀ ht₀,div_le_iff₀ ht₀]
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ht 2
    nlinarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (exp_pos _).le) (by positivity))

lemma density_bound (j : Fin 2) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    |Jet.Strip.density j t y| ≤ envelope := by
  have h : 1/(1+|y|)^2 ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))) |>.trans_eq (by norm_num)
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr (abs_nonneg _))).trans
    ((density_weight j ht ht' y).trans (mul_le_of_le_one_right envelope_pos.le h))

lemma shift_moment (x u : ℝ) :
    1+u^2 ≤ 8*(1+x^2)*exp |u-x| := by
  have h₁ : 1+(u-x)^2 ≤ 4*exp |u-x| := by
    have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (|u-x|/2)) 2
    rw [sq (exp _),← exp_add,add_halves] at h
    nlinarith [sq_abs (u-x),abs_nonneg (u-x)]
  have h₂ : 1+u^2 ≤ 2*(1+x^2)*(1+(u-x)^2) := by
    nlinarith [sq_nonneg (u-2*x),mul_nonneg (sq_nonneg x) (sq_nonneg (u-x))]
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring))

def majorant (x u : ℝ) := 16*(1+x^2)*envelope*(1/(1+|x-u|)^2)

lemma majorizes (j : Fin 2) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (u x : ℝ)
    {r : ℝ} (hr : |r| ≤ 2) :
    (1+u^2)*|Jet.Strip.density j t (u-x) * r| ≤ majorant x u := by
  rw [abs_mul]
  calc
    _ ≤ (8*(1+x^2)*exp |u-x|)*(|Jet.Strip.density j t (u-x)| * 2) :=
      mul_le_mul (shift_moment _ _) (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
        (by positivity) (by positivity)
    _ = 16*(1+x^2)*(|Jet.Strip.density j t (u-x)| * exp |u-x|) := by ring
    _ ≤ _ := by
      rw [majorant,abs_sub_comm x u,mul_assoc (16*(1+x^2))]
      exact mul_le_mul_of_nonneg_left (density_weight j ht ht' _) (by positivity)

lemma majorant_integral (x : ℝ) :
    Integrable (majorant x) ∧ (∫ u, majorant x u) ≤ 16*π*envelope*(1+x^2) := by
  obtain ⟨hi,h⟩ := cauchy_kernel (show (0:ℝ) < 1 by norm_num)
  have he := (integrable_comp_sub_left (fun y : ℝ => 1/(1+|y|)^2) x).mpr hi
  refine ⟨he.const_mul _,?_⟩
  unfold majorant
  rw [integral_const_mul,integral_sub_left_eq_self (fun y : ℝ => 1/(1+|y|)^2) volume x]
  have := envelope_pos
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end Kpz.Profile.Cut.Smear
