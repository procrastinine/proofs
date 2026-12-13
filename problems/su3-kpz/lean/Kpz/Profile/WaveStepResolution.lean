import Kpz.Profile.WaveStepBlock

/-!
# Resolving an averaged interval around the origin

For a window displaced by u from zero to a, the mean charge can be
written as the difference of two increments of |x|+Γ(x). Monotonicity
away from its minimum makes this difference uniformly positive when
the mean location of the window is at most a from the origin.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

variable {a x : ℝ}

def expectedWindow (G : ℝ → ℝ) (a x : ℝ) :=
  (variance G (x+2*a) - variance G (x+a) - (variance G x - variance G (x-a))) / (4*a^2)

lemma shiftedIntegral_eq (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) (a x : ℝ) :
    shiftedIntegral (profile μ) a x = (a + variance G x - variance G (x+a))/2 := by
  have hm (y : ℝ) : min y 0 = (y-|y|)/2 := by
    rcases le_total y 0 with h|h
    · rw [min_eq_left h,abs_of_nonpos h]
      ring
    rw [min_eq_right h,abs_of_nonneg h]
    ring
  rw [shiftedIntegral,profile_primitive hc he hi hμ,hm,hm,variance,variance]
  ring

lemma expectedWindow_eq (hc : Continuous G) (he : Function.Even G)
    (hi : Integrable G) (hμ : FrequencyLaw G μ) (a x : ℝ) :
    expectedWindow G a x = windowAverage (profile μ) a x / (2*a) := by
  rw [expectedWindow,windowAverage,shiftedIntegral_eq hc he hi hμ,
    shiftedIntegral_eq hc he hi hμ,sub_add_cancel,add_assoc x,← two_mul]
  ring

lemma expectedWindow_symm (G : ℝ → ℝ) (a x : ℝ) :
    expectedWindow G a (-a-x) = expectedWindow G a x := by
  rw [expectedWindow,expectedWindow,show -a-x+2*a = -(x-a) by ring,
    show -a-x+a = -x by ring,show -a-x-a = -(x+2*a) by ring,
    show -a-x = -(x+a) by ring]
  rw [variance_even G (x-a),variance_even G x,variance_even G (x+a),variance_even G (x+2*a)]
  ring

private lemma variance_mono (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) {u v : ℝ}
    (hu : |u| ≤ |v|) : variance G u ≤ variance G v := by
  have he (z : ℝ) : variance G |z| = variance G z := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,variance_even]
  have hm := h.momentCoefficient_pos hd hH h0 ht zero_lt_one (by norm_num)
  have hs := signConstant_pos
  have hp := sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg u) hu 2)
  have hg := variance_growth h hd hH h0 ht hμ (abs_nonneg _) hu
  rw [he,he] at hg
  exact sub_nonneg.mp (le_trans (by positivity) hg)

private lemma right_lower (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha : 0 < a) (hx : |x| ≤ a/2) :
    signConstant/(2*(3*a+momentCoefficient G 1)) ≤ expectedWindow G a x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hp := h.momentCoefficient_pos hd hH h0 ht zero_lt_one (by norm_num)
  have hn := variance_mono h hd hH h0 ht hμ (u := x) (v := x-a) (by
    rw [abs_of_nonpos (by linarith : x-a ≤ 0)]
    exact hx.trans (by linarith))
  have hg := variance_growth h hd hH h0 ht hμ
    (show 0 ≤ x+a by linarith) (show x+a ≤ x+2*a by linarith)
  have hs := signConstant_pos
  rw [expectedWindow,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_sub_iff_add_le.mpr (le_trans (add_le_of_nonpos_right (sub_nonpos.mpr hn)) hg))
  rw [div_mul_eq_mul_div]
  have h₁ : 0 < x+2*a+momentCoefficient G 1 := by linarith
  have h₂ : 2*a^2 ≤ (x+2*a)^2-(x+a)^2 := by nlinarith
  refine le_trans (b := signConstant*(2*a^2)/(3*a+momentCoefficient G 1)) ?_ ?_
  · exact le_of_eq (by field_simp; ring)
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ signConstant*(2*a^2)) h₁
    (show x+2*a+momentCoefficient G 1 ≤ 3*a+momentCoefficient G 1 by linarith)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hs.le) h₁.le)

theorem expectedWindow_positive (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha : 0 < a) (hx : |x+a/2| ≤ a) :
    signConstant/(2*(3*a+momentCoefficient G 1)) ≤ expectedWindow G a x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases le_total (-a/2) x with hm|hm
  · exact right_lower h hd hH h0 ht hμ ha (abs_le.mpr (by constructor <;> linarith))
  rw [← expectedWindow_symm]
  exact right_lower h hd hH h0 ht hμ ha (abs_le.mpr (by constructor <;> linarith))

def localAverage (q : Matrix (Fin d) (Fin d) ℂ) (t a x : ℝ) :=
  windowAt (ct q t) (|t|^(2/3:ℝ)) a x / (2*a)

theorem Convergence.local_rate {δ : ℝ} (hδ : Convergence q (profile μ) δ)
    (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ a : ℝ, 0 < a → ∀ x : ℝ,
      |localAverage q t a x - expectedWindow G a x| ≤ C / √(a^3 * |t|^(δ/2)) := by
  have hp := profile_integrable (first_frequency h hd hH h0 ht hμ)
  obtain ⟨C,hC,he⟩ := hδ.windowAt_rate hH h0 ht hp
  refine ⟨C/2,by positivity,?_⟩
  intro t ht' a ha x
  rw [localAverage,expectedWindow_eq h.continuous (h.even hd hH h0 ht)
    (h.integrable hd hH h0 ht) hμ,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*a)]
  refine (div_le_div_of_nonneg_right (he t ht' a ha x) (by positivity : 0 ≤ 2*a)).trans_eq ?_
  rw [show a^3*|t|^(δ/2) = a^2*(a*|t|^(δ/2)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  ring

end Kpz.Profile.Step
