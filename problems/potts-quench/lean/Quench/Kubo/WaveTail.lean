module

public import Quench.Kubo.Brillouin

/-!
# Spatial continuity and tightness of positive momentum weights

Average the loss of a cosine over the first D sites. A mode that
completes at least one turn within this distance loses at least half
its initial value on average.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Real
open scoped Classical

variable {n : ℕ} {p : ℝ} {k : ℤ}

theorem mean_loss {D : ℕ} (hp : |p| ≤ π) (hD : 2*π ≤ D*|p|) :
    (D:ℝ) ≤ 2 * ∑ d ∈ range D, (1 - cos (p*d)) := by
  let z := Complex.exp (p*Complex.I)
  let S := ∑ d ∈ range D, z^d
  have hs : S.re = ∑ d ∈ range D, cos (p*d) := by
    rw [show S = _ from rfl,Complex.re_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show z = _ from rfl,← Complex.exp_nat_mul,
      show (d:ℂ)* (p*Complex.I) = ((p*d:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hu : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul,show S = _ from rfl,geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,show z = _ from rfl,Complex.norm_exp_ofReal_mul_I,one_pow,norm_one]
    norm_num
  have hl : 4 ≤ D * ‖z-1‖ := by
    dsimp only [z]
    rw [mul_comm (p:ℂ),Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hx := mul_abs_le_abs_sin (x := p/2)
      (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hx
    apply le_of_mul_le_mul_right _ pi_pos
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg D)]
  have hb : 2*‖S‖ ≤ D := by
    linarith [mul_le_mul_of_nonneg_left hl (norm_nonneg S),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg D)]
  rw [sum_sub_distrib,← hs,sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith [Complex.re_le_norm S]

theorem tail_weight {ι : Type*} [Fintype ι] {D : ℕ} (hD : 0 < D)
    {F p H : ι → ℝ} {ε : ℝ}
    (hF : ∀ i, 0 ≤ F i) (hp : ∀ i, |p i| ≤ π)
    (hH : ∀ i, H i = 0 ∨ (H i ≤ F i ∧ 2*π ≤ D*|p i|))
    (h : ∀ d ∈ range D, ∑ i, F i * (1 - cos (p i*d)) ≤ ε) :
    ∑ i, H i ≤ 2*ε := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ i, 2 * ∑ d ∈ range D, F i * (1 - cos (p i*d)) := by
      refine sum_le_sum fun i _ => ?_
      rcases hH i with he|⟨he,hw⟩
      · rw [he,mul_zero]
        exact mul_nonneg (by norm_num) (sum_nonneg fun d _ =>
          mul_nonneg (hF i) (sub_nonneg.mpr (cos_le_one _)))
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D)).trans ?_
      linarith [mul_le_mul_of_nonneg_right (mean_loss (hp i) hw) (hF i)]
    _ ≤ 2 * (∑ _ ∈ range D, ε) := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum h) (by norm_num)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end Quench.Potts.Kubo
end
