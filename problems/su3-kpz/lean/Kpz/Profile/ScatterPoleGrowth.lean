import Kpz.Profile.ScatterDenominator

/-!
# Variation of a denominator on a short real interval

On an interval of length ε/(4(n+1)), where ε bounds the distance
to the poles, a denominator of degree n grows by at most a factor
of two. The relative error is linear in the interval length.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter

variable {n : ℕ} {ε x y a b : ℝ} {I : Set ℝ} {D : ℝ → ℂ}

lemma simple_exp_growth {r : ℝ} (hr : 0 ≤ r) (hn : n*r ≤ 1/2) :
    (1+r)^n - 1 ≤ 2*((n:ℝ)+1)*r := by
  have h : (1+r)^n ≤ Real.exp (n*r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp r) _
  have ha := Real.add_one_le_exp (-(n*r))
  rw [Real.exp_neg,← one_div] at ha
  have hb := (le_div_iff₀ (Real.exp_pos _)).mp ha
  have hc : Real.exp (n*r) ≤ 1+2*(n*r) := by
    apply le_of_mul_le_mul_left _ (show 0 < -(n*r)+1 by linarith)
    rw [mul_comm (-(n*r)+1)] at hb
    nlinarith [mul_nonneg (show 0 ≤ n*r by positivity) (show 0 ≤ 1-2*(n*r) by linarith)]
  linarith

def window (n : ℕ) (ε : ℝ) := ε / (4*((n:ℝ)+1))

lemma window_pos (he : 0 < ε) (n : ℕ) : 0 < window n ε := by
  unfold window
  positivity

lemma window_eq (he : 0 < ε) (n : ℕ) :
    2*((n:ℝ)+1) * (window n ε / ε) = 1/2 := by
  unfold window
  field_simp
  ring

lemma window_le (_he : 0 < ε) (hu : ε ≤ 1) (n : ℕ) : window n ε ≤ 1/4 := by
  rw [window,div_le_iff₀ (by positivity : 0 < 4*((n:ℝ)+1))]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma window_interval (he : 0 < ε) (hu : ε ≤ 1) (_hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hxy : x ≤ y) (hd : |x-y| ≤ window n ε) :
    ∃ a b : ℝ, Icc a b ⊆ Ioo (-1:ℝ) 1 ∧ x ∈ Icc a b ∧ y ∈ Icc a b ∧ b-a = window n ε := by
  refine ⟨y-window n ε,y,?_,?_,?_,by ring⟩
  · intro z hz
    exact ⟨by linarith [hz.1,hy.1,window_le he hu n],hz.2.trans_lt hy.2⟩
  · exact ⟨by linarith [(abs_le.mp hd).1],hxy⟩
  exact ⟨by linarith [window_pos he n],le_rfl⟩

namespace Denominator

lemma short_growth (h : Denominator I ε n D) (hx : x ∈ I) (hy : y ∈ I)
    (hd : |x-y| ≤ window n ε) :
    ‖D y-D x‖ ≤ 2*((n:ℝ)+1)*(|x-y|/ε)*‖D x‖ := by
  have he := h.pos
  have hm : n*(|x-y|/ε) ≤ 1/2 := by
    rw [← window_eq he n]
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (div_le_div_of_nonneg_right hd he.le) (by positivity) (by positivity)
  have h' := h.growth x hx y hy
  rw [abs_sub_comm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (simple_exp_growth (by positivity) hm)
    (norm_nonneg _))

lemma short_norm (h : Denominator I ε n D) (hx : x ∈ I) (hy : y ∈ I)
    (hd : |x-y| ≤ window n ε) : ‖D y‖ ≤ 2*‖D x‖ := by
  have he := h.pos
  have hs := h.short_growth hx hy hd
  have hu : 2*((n:ℝ)+1)*(|x-y|/ε)*‖D x‖ ≤ 2*((n:ℝ)+1)*(window n ε/ε)*‖D x‖ := by
    gcongr
  rw [window_eq he n] at hu
  linarith [norm_sub_norm_le (D y) (D x), norm_nonneg (D x)]

end Denominator
end Kpz.Profile.Scatter
