module

public import Quench.Potts.Contact.Low

/-!
# The four-aspect comparison on the entire high spectrum
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

theorem high_constants :
    exp (-(3/16)*4.6) ≤ 0.4223 ∧ 0.0286 ≤ exp (-(37/48)*4.6) ∧
      exp (-(4/9)*4.6) ≤ 0.14 := by
  have h₀ := abs_le.mp (exp_enclosure (-(3/16)*4.6) (-0.8625) 0.42210
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h₁ := abs_le.mp (exp_enclosure (-(37/48)*4.6/4) (-0.88646) 0.41210
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h₂ := abs_le.mp (exp_enclosure (-(4/9)*4.6/3) (-0.68148) 0.50587
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  refine ⟨by linarith,?_,?_⟩
  · have h : 0.412 ≤ exp (-(37/48)*4.6/4) := by linarith
    have hg := pow_le_pow_left₀ (by norm_num) h 4
    rw [← exp_nat_mul] at hg
    norm_num at hg
    linarith
  have h : exp (-(4/9)*4.6/3) ≤ 0.506 := by linarith
  have hg := pow_le_pow_left₀ (exp_pos _).le h 3
  rw [← exp_nat_mul] at hg
  norm_num at hg
  linarith

theorem high (hb : Range b) (hx : 4.6 ≤ x) : 0.002 ≤ gap b x := by
  obtain ⟨h₁,h₂,h₃⟩ := high_constants
  let t := exp (-(3/16)*(x-4.6))
  have ht : 0 < t := exp_pos _
  have ht' : t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have he₁ : b*exp (-(3/16)*x) ≤ 1.12*0.4223*t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul hb.2 h₁ (exp_pos _).le (by norm_num)) ht.le)
    unfold t
    rw [mul_assoc b,← exp_add,show -(3/16)*4.6 + -(3/16)*(x-4.6) = -(3/16)*x by ring]
  have he₂ : 0.0286*(5*t-4) ≤ exp (-(37/48)*x) := by
    have h : 5*t-4 ≤ t^5 := by
      have h₁ : 0 ≤ (1-t)^2*(t^3+2*t^2+3*t+4) := by positivity
      linarith only [h₁]
    refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num)) ?_
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ t^5)).trans ?_
    unfold t
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    linarith
  have he₃ : exp (-(4/9)*x) ≤ 0.14 :=
    le_trans (exp_le_exp.mpr (by linarith)) h₃
  have hc : 1.25 ≤ b^3*(0.9995-0.44*b*exp (-(4/9)*x)) := by
    have hj := mul_le_mul (mul_le_mul_of_nonneg_left hb.2
      (by norm_num : (0:ℝ) ≤ 0.44)) he₃ (exp_pos _).le (by norm_num)
    exact le_trans (by norm_num : (1.25:ℝ) ≤ 1.105^3*(0.9995-0.44*1.12*0.14))
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) hb.1 3) (sub_le_sub_left hj _)
        (by norm_num) (by positivity))
  have hc' := mul_le_mul_of_nonneg_right hc (exp_pos (-(37/48)*x)).le
  rw [mul_assoc (b^3),sub_mul, mul_assoc (0.44*b),← exp_add,
    show -(4/9)*x + -(37/48)*x = -(175/144)*x by ring] at hc'
  unfold gap
  linarith only [he₁,he₂,hc',ht']

end Quench.Potts.Contact
end
