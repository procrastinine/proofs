import Kpz.ThermalCorrected.StationaryResponse

/-!
# Leading coefficient of a marked spin response

The first power correction is uniform as the inverse rapidity ratio
varies. The remaining bounded term may depend on the chosen ratio.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

open Kpz.Setting

variable {p : I → ℂ} {l : I → ℤ} {A B C D k : ℝ}

variable {a s u E θ : ℝ} {F P : ℂ}

private lemma quotient (x : ℂ) (δ : ℝ) (hd : 0 < δ)
    (hp : ‖(1-P)-((2*δ:ℝ):ℂ)‖ ≤ B)
    (hf : ‖F-((2*δ:ℝ):ℂ)*x‖ ≤ A) (hg : ‖P‖ ≤ 1-δ) :
    ‖F / (1-P) - x‖ ≤ (A+B*‖x‖)/δ := by
  have hm : δ ≤ ‖1-P‖ := by
    have h := norm_sub_norm_le (1:ℂ) P
    rw [norm_one] at h
    linarith
  have hz := norm_pos_iff.mp (hd.trans_le hm)
  rw [div_sub' hz,norm_div]
  have he : ‖F-(1-P)*x‖ ≤ A+B*‖x‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (((2*δ:ℝ):ℂ)*x) _).trans
      (add_le_add hf ?_)
    rw [norm_sub_rev,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg x)
  exact div_le_div₀ ((norm_nonneg _).trans he) he hd hm

def principal (s a u : ℝ) : ℂ := (((s+2)*a*u : ℝ):ℂ)

lemma principal_le (hs : 1 ≤ s) (ha : 0 < a) (u : ℝ) :
    ‖principal s a u‖ ≤ (3*s)*a*|u| := by
  rw [principal,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos ha,
    abs_of_nonneg (by linarith : 0 ≤ s+2)]
  gcongr
  linarith

theorem quotient_error (hs : 1 ≤ s) (ha : 0 < a) (hθ : 0 < θ) (he : 0 ≤ E)
    (hp : ‖(1-P)-((2*(θ*a^2/s^2):ℝ):ℂ)‖ ≤ E/s^2)
    (hf : ‖F-((2*(θ*a^2/s^2):ℝ):ℂ)*principal s a u‖ ≤ a*E/s)
    (hg : ‖P‖ ≤ 1-θ*a^2/s^2) :
    ‖F / (1-P) - principal s a u‖ ≤ (1+3*|u|)*E*s/(θ*a) := by
  have hs₀ := zero_lt_one.trans_le hs
  refine (quotient _ _ (by positivity) hp hf hg).trans ?_
  calc
    _ ≤ (a*E/s+E/s^2*((3*s)*a*|u|))/(θ*a^2/s^2) := by
      gcongr
      exact principal_le hs ha u
    _ = _ := by field_simp

def markedCost (a θ u E : ℝ) := a*E + 6*θ*a^3*|u|

lemma signed_amplitude (hs : 1 ≤ s) (ha : 0 < a) (hθ : 0 < θ)
    (hf : ‖F-((2*(θ*a^2/s^2):ℝ):ℂ)*principal s a u‖ ≤ a*E/s) :
    ‖F‖ ≤ markedCost a θ u E / s := by
  have hs₀ := zero_lt_one.trans_le hs
  refine (norm_le_norm_sub_add F _).trans (le_trans (add_le_add hf
      (d:=2*(θ*a^2/s^2)*((3*s)*a*|u|)) ?_) ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (principal_le hs ha u) (by positivity)
  · unfold markedCost
    field_simp
    exact le_of_eq (by ring)

theorem scalar_error (hs : 1 ≤ s) (ha : 0 < a) (hθ : 0 < θ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : ‖(1-P)-((2*(θ*a^2/s^2):ℝ):ℂ)‖ ≤ (C*a^3+D/s)/s^2)
    (hf : ‖F-((2*(θ*a^2/s^2):ℝ):ℂ)*principal s a u‖ ≤ a*(C*a^3+D/s)/s)
    (hg : ‖P‖ ≤ 1-θ*a^2/s^2) :
    ‖F / (1-P) - principal s a u‖ ≤
      ((1+3*|u|)*C/θ)*s*a^2 + (1+3*|u|)*D/(θ*a) := by
  have hs₀ := zero_lt_one.trans_le hs
  refine (quotient_error hs ha hθ (by positivity) hp hf hg).trans_eq ?_
  field_simp

end Kpz.ThermalTransport.FiniteRow.Renewal
