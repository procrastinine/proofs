module

public import Quench.Potts.Analytic.SineInterpolation

/-!
# Undoing the periodic factor and covering both endpoints
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}

variable {f : ℂ → ℂ} {M : ℝ}

def weighted (f : ℂ → ℂ) (T : ℝ) (z : ℂ) := weight T z * f z

theorem weight_error_div (hz : |z.im| ≤ B) (ht : B ≤ T) :
    ‖weight T z - 1‖ ≤ 3 * exp (π*B)^2 / exp (π*T)^2 := by
  refine (weight_error hz ht).trans_eq ?_
  rw [show -(2*π*(T-B)) = 2*(π*B)-2*(π*T) by ring,exp_sub,show ∀ t, exp (2*t) = exp t ^ 2
    from fun t => by rw [two_mul,exp_add,sq],show exp (2*(π*T)) = exp (π*T)^2 by rw [two_mul,exp_add,sq]]
  ring

theorem weight_large (hz : |z.im| ≤ B) (ht : B + 1 ≤ T) : 1/2 ≤ ‖weight T z‖ := by
  have he : 9 ≤ exp (2*π*(T-B)) := by
    have h : 3 ≤ exp (π*(T-B)) := by
      have hi := mul_le_mul two_le_pi (show 1 ≤ T-B by linarith) (by norm_num) pi_pos.le
      linarith [add_one_le_exp (π*(T-B))]
    rw [mul_assoc,two_mul,exp_add]
    nlinarith
  have h := weight_error hz (show B ≤ T by linarith)
  rw [exp_neg,← div_eq_mul_inv] at h
  have hv : 3 / exp (2*π*(T-B)) ≤ 1/2 := (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  have hu := norm_sub_norm_le 1 (weight T z)
  rw [norm_sub_rev,norm_one] at hu
  linarith

theorem remove_weight (H : Bounds (weighted f T) a T M) (hz : Core a T B z) :
    ‖f z - sample (weighted f T u) (weighted f T v) z‖ ≤
      16012*M * exp (π*B)^3 / exp (π*T)^3 := by
  let A := sample (weighted f T u) (weighted f T v) z
  have he : weight T z * (f z-A) = weighted f T z - A - (weight T z-1) * A := by
    unfold weighted
    ring
  have hm := H.coef
  have ha : ‖A‖ ≤ exp (π*B) * (2*M/exp (π*T)) :=
    (H.sample_le z).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.level pi_pos.le)) (by positivity))
  have hw := weight_error_div hz.level (show B ≤ T by linarith [hz.height])
  have hc : ‖(weight T z-1)*A‖ ≤ 6*M * exp (π*B)^3 / exp (π*T)^3 := by
    rw [norm_mul]
    refine (mul_le_mul hw ha (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h := mul_le_mul_of_nonneg_right (weight_large hz.level hz.height) (norm_nonneg (f z-A))
  rw [← norm_mul,he] at h
  have hb : ‖weighted f T z - A‖ ≤ 8000*M * exp (π*B)^3 / exp (π*T)^3 := H.interpolate hz
  change ‖f z-A‖ ≤ _
  simp only [div_eq_mul_inv] at hb hc ⊢
  linarith [norm_sub_le (weighted f T z-A) ((weight T z-1)*A)]

/-- Uniform control at and slightly beyond both endpoints. -/
def compact (B : ℝ) := {z : ℂ | -(1/16) ≤ z.re ∧ z.re ≤ 1 + 1/16 ∧ |z.im| ≤ B}

theorem compact_core (hz : z ∈ compact B) (ht : B+1 ≤ T) :
    ∃ a, |a| ≤ 1/8 ∧ Core a T B z := by
  obtain ⟨hl,hr,hi⟩ := hz
  rcases le_total z.re (1/2) with he|he
  · exact ⟨-(1/8),by norm_num,⟨by linarith,by linarith,hi,ht⟩⟩
  · exact ⟨1/8,by norm_num,⟨by linarith,by linarith,hi,ht⟩⟩

/-- A single pair of coefficients works on the whole compact rectangle.
The constants are independent of the height of the larger slab. -/
theorem recover (H : ∀ a, |a| ≤ 1/8 → Bounds (weighted f T) a T M)
    (hz : z ∈ compact B) (ht : B+1 ≤ T) :
    ‖f z - sample (weighted f T u) (weighted f T v) z‖ ≤
      16012*M * exp (π*B)^3 / exp (π*T)^3 := by
  obtain ⟨a,ha,hz'⟩ := compact_core hz ht
  exact remove_weight (H a ha) hz'

end Quench.Potts.Interpolation
end
