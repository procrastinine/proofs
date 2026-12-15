module

public import Kpz.Profile.WaveQuarticTaylor

/-!
# Local bounds for a change of resolution

Only the value up to an additive constant and the fourth derivative
are needed on a small momentum window. Beyond the window we use
the accuracy of the two measurements relative to the same limit.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.Quartic

/-- On the larger interval the constant may depend on the resolution.
The fourth derivative is needed only up to the radius itself. -/
structure Window (f : ℝ → ℝ) (r α γ C : ℝ) : Prop where
  centered : ∃ z : ℝ, ∀ x : ℝ, |x| ≤ r^α →
    |f x - z| ≤ C * (1 + |x|/r)^2 * r^(2+γ)
  fourth : ∀ x : ℝ, |x| ≤ r →
    |iteratedDeriv 4 f x| ≤ C * (1 + |x|/r)^2 * r^(γ-2)

namespace Window

variable {f : ℝ → ℝ} {r α γ C K b c : ℝ}

lemma oscillation (h : Window f r α γ C) (hr : 0 < r) (hC : 0 ≤ C)
    {x : ℝ} (hx : r ≤ |x|) (hu : |x| ≤ r^α) :
    |f x - f 0| ≤ 5*C * r^γ * |x|^2 := by
  obtain ⟨z,hz⟩ := h.centered
  have h₀ := hz 0 (by rw [abs_zero]; positivity)
  rw [abs_zero,zero_div,add_zero,one_pow,mul_one] at h₀
  have h₁ := hz x hu
  apply (abs_sub_le (f x) z (f 0)).trans
  rw [abs_sub_comm z]
  rw [Real.rpow_add hr,Real.rpow_two] at h₀ h₁
  have hs : (1+|x|/r)^2 * r^2 ≤ 4 * |x|^2 := by
    rw [← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ hr.ne']
    nlinarith only [hx,hr]
  have hv := pow_le_pow_left₀ hr.le hx 2
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left hs (show 0 ≤ C*r^γ by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ C*r^γ by positivity)]

lemma small_remainder (h : Window f r α γ C) (hr : 0 < r) (hC : 0 ≤ C)
    (he : Function.Even f) (hd : ContDiff ℝ 4 f)
    (hc : 0 ≤ c) (hc' : c ≤ 2)
    {x : ℝ} (hx : |x| ≤ r) :
    |f x - f 0 - iteratedDeriv 2 f 0 * x^2 / 2| ≤ C * r^(γ-c) * |x|^(2+c) := by
  have ht (y : ℝ) (hy : |y| ≤ r) : |iteratedDeriv 4 f y| ≤ 4*C * r^(γ-2) := by
    apply (h.fourth y hy).trans
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hv := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |y|/r)
      (show 1 + |y|/r ≤ 2 by linarith only [(div_le_one hr).mpr hy]) 2
    linarith only [mul_le_mul_of_nonneg_left hv hC]
  apply (even_taylor he hd ht hx).trans
  have hs : |x|^4 ≤ r^(2-c) * |x|^(2+c) := by
    by_cases h₀ : x = 0
    · simp [h₀,Real.zero_rpow (show 2+c ≠ 0 by linarith)]
    have hu := Real.rpow_le_rpow (abs_nonneg x) hx (sub_nonneg.mpr hc')
    apply le_trans _ (mul_le_mul_of_nonneg_right hu
      (show 0 ≤ |x|^(2+c) by positivity))
    rw [← Real.rpow_add (abs_pos.mpr h₀),show 2-c+(2+c) = (4:ℕ) by push_cast; ring,
      Real.rpow_natCast]
  have hl := mul_le_mul_of_nonneg_left hs (show 0 ≤ C*r^(γ-2) by positivity)
  rw [← mul_assoc (C*r^(γ-2)),mul_assoc C (r^(γ-2)) (r^(2-c)),← Real.rpow_add hr,
    show γ-2+(2-c) = γ-c by ring] at hl
  linarith only [hl,show 0 ≤ C*r^(γ-2) * |x|^4 by positivity]

/-- The estimate on second derivatives follows from the two window estimates. -/
lemma second (h : Window f r α γ C) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : α ≤ 1) (hC : 0 ≤ C) (he : Function.Even f) (hd : ContDiff ℝ 4 f) :
    |iteratedDeriv 2 f 0| ≤ 12*C * r^γ := by
  have hv : r ≤ r^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr' ha
  have h₀ := h.oscillation hr hC (x := r) (by rw [abs_of_pos hr]) (by rwa [abs_of_pos hr])
  have h₁ := h.small_remainder hr hC he hd le_rfl (by norm_num : (0:ℝ) ≤ 2)
    (x := r) (by rw [abs_of_pos hr])
  rw [sub_zero,add_zero,Real.rpow_two] at h₁
  rw [abs_of_pos hr] at h₀ h₁
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  rw [← abs_of_pos (sq_pos_of_pos hr),← abs_mul,abs_le,abs_of_pos (sq_pos_of_pos hr)]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁]

lemma center (h : Window f r α γ C) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : α ≤ 1) (hC : 0 ≤ C) (hb : b ≤ 2+γ) (hf : |f r| ≤ K * r^b) :
    |f 0| ≤ (K + 5*C) * r^b := by
  have hv : r ≤ r^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr' ha
  have h₀ := h.oscillation hr hC (x := r) (by rw [abs_of_pos hr]) (by rwa [abs_of_pos hr])
  rw [abs_of_pos hr] at h₀
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hr hr' hb
  rw [Real.rpow_add hr,Real.rpow_two] at h₁
  have ht := abs_sub_le (f 0) (f r) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  linarith only [hf,h₀,ht,mul_le_mul_of_nonneg_left h₁ hC]

/-- Beyond the window we need only the size of the increment. The two
weights in the upper bound will be summed separately over the radii. -/
lemma remainder (h : Window f r α γ C) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : α ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (he : Function.Even f) (hd : ContDiff ℝ 4 f) (hb : b ≤ 2+γ)
    (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hf : ∀ x : ℝ, r ≤ |x| → |x| ≤ 1 → |f x| ≤ K * r^b)
    (x : ℝ) (hx : |x| ≤ 1) :
    |f x - f 0 - iteratedDeriv 2 f 0 * x^2 / 2| ≤
      (11*C * r^(γ-c) + (2*K + 5*C) * r^(b-α*(2+c))) * |x|^(2+c) := by
  rw [add_mul]
  rcases le_total |x| r with hs|hs
  · apply (h.small_remainder hr hC he hd hc hc' hs).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    gcongr
    linarith
  have hl : C * r^γ * |x|^2 ≤ C * r^(γ-c) * |x|^(2+c) := by
    have hp := Real.rpow_le_rpow hr.le hs hc
    rw [Real.rpow_add (hr.trans_le hs),Real.rpow_two]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
      (show 0 ≤ C * r^(γ-c) by positivity))
    rw [mul_comm (|x|^2),← mul_assoc (C * r^(γ-c)),
      mul_assoc C (r^(γ-c)) (r^c),← Real.rpow_add hr,
      sub_add_cancel]
  have ht := h.second hr hr' ha hC he hd
  have hq : |iteratedDeriv 2 f 0 * x^2 / 2| ≤ 6*C * r^(γ-c) * |x|^(2+c) := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hl,mul_le_mul_of_nonneg_right ht (sq_nonneg |x|)]
  apply (abs_sub _ _).trans
  rcases le_total |x| (r^α) with hu|hu
  · apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [h.oscillation hr hC hs hu,hq,hl]
  have hv := h.center hr hr' ha hC hb (hf r (by rw [abs_of_pos hr]) (by rwa [abs_of_pos hr]))
  have hw : (2*K + 5*C) * r^b ≤ (2*K + 5*C) * r^(b-α*(2+c)) * |x|^(2+c) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hu (show 0 ≤ 2+c by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (2*K + 5*C) * r^(b-α*(2+c)) by positivity))
    rw [← Real.rpow_mul hr.le,mul_assoc,← Real.rpow_add hr,sub_add_cancel]
  linarith only [hw,hv,hq,hf x hs hx,abs_sub (f x) (f 0),
    show 0 ≤ C * r^(γ-c) * |x|^(2+c) by positivity]

end Window

end Kpz.Profile.Quartic
