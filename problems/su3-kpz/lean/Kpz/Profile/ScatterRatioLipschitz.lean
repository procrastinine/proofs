import Kpz.Profile.ScatterMarkov
import Kpz.Profile.ScatterPoleGrowth
import Kpz.Profile.ScatterMatrixRatio

/-!
# Lipschitz estimates for bounded rational functions

A local estimate on the numerator and the relative variation of
the denominator combine to give a global bound which is polynomial
in the degree, with a single inverse power of the pole distance.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.LocalRatio

variable {n : ℕ} {ε x y B : ℝ} {f : ℝ → ℂ}

lemma short_on {a b : ℝ} (h : LocalRatio (Ioo (-1) 1) ε n f)
    (hI : Icc a b ⊆ Ioo (-1:ℝ) 1) (hw : b-a = window n ε)
    (hb : ∀ t ∈ Icc a b, ‖f t‖ ≤ B) (hx' : x ∈ Icc a b) (hy' : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ 34*B*((n:ℝ)+1)^4*|x-y|/ε := by
  obtain ⟨D,P,hD,hP,he⟩ := h
  have hε := hD.pos
  have hd : |x-y| ≤ window n ε := by
    rw [← hw,abs_le]
    constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  have hab : a < b := sub_pos.mp (hw.symm ▸ window_pos hε n)
  have hX := hI hx'
  have hY := hI hy'
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb x hx')
  have ht (t : ℝ) (ht : t ∈ Icc a b) : ‖P t‖ ≤ 2*‖D x‖*B := by
    have hd' : |x-t| ≤ window n ε := by
      rw [← hw,abs_le]
      constructor <;> linarith [hx'.1,hx'.2,ht.1,ht.2]
    rw [he t (hI ht), norm_mul]
    exact mul_le_mul (hD.short_norm hX (hI ht) hd') (hb t ht)
      (norm_nonneg _) (by positivity)
  have hp := hP.lipschitz_closed hab ht hx' hy'
  rw [hw] at hp
  have hs := hD.short_growth hX hY hd
  have ha : 2*((n:ℝ)+1) ≤ 2*((n:ℝ)+1)^4 := by
    have hl : 1 ≤ (n:ℝ)+1 := by simp
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) (by norm_num)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hD.ne x hX))
  calc
    ‖D x‖ * ‖f x - f y‖ = ‖P x - P y + (D y-D x)*f y‖ := by
      rw [← norm_mul,he x hX,he y hY]
      congr 1
      ring
    _ ≤ ‖P x-P y‖ + ‖(D y-D x)*f y‖ := norm_add_le _ _
    _ ≤ 4 * (2*‖D x‖*B)*((n:ℝ)+1)^3*|x-y|/window n ε +
        2*((n:ℝ)+1)^4*(|x-y|/ε)*‖D x‖*B := by
      rw [norm_mul]
      refine add_le_add hp (mul_le_mul (hs.trans ?_) (hb y hy') (norm_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (norm_nonneg _)
    _ = _ := by
      unfold window
      field_simp
      ring

lemma short (h : LocalRatio (Ioo (-1) 1) ε n f) (hu : ε ≤ 1)
    (hb : ∀ t ∈ Ioo (-1:ℝ) 1, ‖f t‖ ≤ B) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hxy : x ≤ y) (hd : |x-y| ≤ window n ε) :
    ‖f x - f y‖ ≤ 34*B*((n:ℝ)+1)^4*|x-y|/ε := by
  have hε : 0 < ε := by
    obtain ⟨_,_,hD,_,_⟩ := h
    exact hD.pos
  obtain ⟨a,b,hI,hx',hy',hw⟩ := window_interval hε hu hx hy hxy hd
  exact h.short_on hI hw (fun t ht => hb t (hI ht)) hx' hy'

lemma long (hε : 0 < ε) (hb : ∀ t ∈ Ioo (-1:ℝ) 1, ‖f t‖ ≤ B)
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (hd : window n ε ≤ |x-y|) : ‖f x - f y‖ ≤ 34*B*((n:ℝ)+1)^4*|x-y|/ε := by
  have hX := hb x ⟨by linarith [hx.1],hx.2⟩
  have hY := hb y ⟨by linarith [hy.1],hy.2⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans hX
  have hn : (n:ℝ)+1 ≤ ((n:ℝ)+1)^4 := le_self_pow₀ (by simp) (by decide)
  have he : ε ≤ |x-y| *(4*((n:ℝ)+1)) := (div_le_iff₀ (by positivity)).mp hd
  rw [le_div_iff₀ hε]
  calc
    _ ≤ (B+B)*ε := mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hX hY)) hε.le
    _ ≤ (B+B)*(|x-y| *(4*((n:ℝ)+1)^4)) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hn (by norm_num)) (abs_nonneg _))) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ B*((n:ℝ)+1)^4*|x-y| by positivity]

theorem lipschitz_of_le (h : LocalRatio (Ioo (-1) 1) ε n f) (hu : ε ≤ 1)
    (hb : ∀ t ∈ Ioo (-1:ℝ) 1, ‖f t‖ ≤ B) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hxy : x ≤ y) :
    ‖f x - f y‖ ≤ 34*B*((n:ℝ)+1)^4*|x-y|/ε := by
  rcases le_total |x-y| (window n ε) with hd|hd
  · exact h.short hu hb hx hy hxy hd
  obtain ⟨_,_,hD,_,_⟩ := h
  exact long hD.pos hb hx hy hd

theorem lipschitz (h : LocalRatio (Ioo (-1) 1) ε n f) (hu : ε ≤ 1)
    (hb : ∀ t ∈ Ioo (-1:ℝ) 1, ‖f t‖ ≤ B) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) :
    ‖f x - f y‖ ≤ 34*B*((n:ℝ)+1)^4*|x-y|/ε := by
  rcases le_total x y with hxy|hyx
  · exact h.lipschitz_of_le hu hb hx hy hxy
  rw [norm_sub_rev, abs_sub_comm]
  exact h.lipschitz_of_le hu hb hy hx hyx

end Kpz.Profile.Scatter.LocalRatio
