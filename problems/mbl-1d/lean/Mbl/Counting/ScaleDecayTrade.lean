module

public import Mbl.Counting.ScaleDecay

/-!
# Choosing the four comparison scales

The short averaging time, number of translates, test time and final
observation window have respective orders d, d³, d⁴ and d⁵ times the
initial scale. Rounding the number of translates up to an integer has
no effect on the order of the bound.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open Real

variable {b : ℝ → ℝ} {C c s₀ d v : ℝ}

/-- The integrated comparison, before choosing the order of the
scales. The test time s can have a fixed positive lower threshold. -/
def Trade (b : ℝ → ℝ) (C c s₀ : ℝ) : Prop :=
  ∀ v u s T : ℝ, 1 ≤ v → v ≤ u → u ≤ s → s ≤ T → s₀ ≤ s →
    ∀ n : ℕ, 0 < n →
      b T ≤ C*(b v - b T + s^2/T^2 + v^2/u^2 + (u+n)/s + √(u/n) + exp (-c*u))

private theorem errors (hc : 0 < c) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    let u := d*v
    let n := ⌈d^3*v⌉₊
    let s := d^4*v
    let T := d^5*v
    s^2/T^2 + v^2/u^2 + (u+n)/s + √(u/n) + exp (-c*u) ≤ (4+1/c)/d := by
  have hd₀ : 0 < d := by linarith
  have hv₀ : 0 < v := by linarith
  let n := ⌈d^3*v⌉₊
  have hn : d^3*v ≤ n := Nat.le_ceil _
  have hn₀ : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hs : (d^4*v)^2/(d^5*v)^2 + v^2/(d*v)^2 ≤ 1/d := by
    field_simp
    linarith
  have hmix : √(d*v/n) ≤ 1/d := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, (div_le_iff₀ hn₀).mpr ?_⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn (sq_nonneg (1/d)))
    field_simp
  have hb : d*v + n ≤ 2*(d^3*v) := by
    have hd₂ : d + 1 ≤ d^3 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd)]
    have hh := mul_le_mul_of_nonneg_right hd₂ hv₀.le
    have hn' : (n:ℝ) < d^3*v + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hshift : (d*v+n)/(d^4*v) ≤ 2/d := by
    rw [div_le_iff₀ (by positivity)]
    refine hb.trans_eq ?_
    field_simp
  have htail : exp (-c*(d*v)) ≤ (1/c)/d := by
    rw [neg_mul, exp_neg, ← one_div, div_div, one_div_le_one_div (by positivity)
      (by positivity)]
    have h := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ c*d)
    linarith [add_one_le_exp (c*(d*v))]
  dsimp only
  change _ + _ + (d*v+n)/(d^4*v) + √(d*v/n) + _ ≤ _
  exact (add_le_add (add_le_add (add_le_add hs hshift) hmix) htail).trans_eq (by ring)

variable (h : Trade b C c s₀)
include h

/-- The recurrence is valid at all scales d ≥ 2, including the scales
where the test time has not yet reached its fixed lower threshold. -/
theorem Trade.step (hC : 0 ≤ C) (hc : 0 < c) (hb : ∀ t : ℝ, 1 ≤ t → b t ∈ Set.Icc (0:ℝ) 1)
    (d v : ℝ) (hd : 2 ≤ d) (hv : 1 ≤ v) :
    b (d^5*v) ≤ C/(1+C)*b v + max s₀ (4+1/c)/d := by
  have hd₁ : 1 ≤ d := by linarith
  have hd₀ : 0 < d := by linarith
  have hv₀ : 0 < v := by linarith
  have hu : v ≤ d*v := le_mul_of_one_le_left hv₀.le hd₁
  have hs : d*v ≤ d^4*v :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hd₁ (by norm_num)) hv₀.le
  have hT : d^4*v ≤ d^5*v :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd₁ (by norm_num)) hv₀.le
  by_cases hm : s₀ ≤ d^4*v
  · have hn : 0 < ⌈d^3*v⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have ht := h v _ _ _ hv hu hs hT hm _ hn
    have he := mul_le_mul_of_nonneg_left (errors hc hd hv) hC
    have hl : b (d^5*v) ≤ C/(1+C)*b v + (4+1/c)/d := by
      rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      linarith [div_nonneg (by positivity : 0 ≤ 4+1/c) hd₀.le]
    exact hl.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (le_max_right _ _) hd₀.le))
  · have hl : d ≤ s₀ :=
      ((le_mul_of_one_le_right hd₀.le hv).trans hs).trans (le_of_not_ge hm)
    refine (hb _ (hv.trans (hu.trans (hs.trans hT)))).2.trans ?_
    exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hb _ hv).1)
      ((one_le_div hd₀).mpr (hl.trans (le_max_left _ _)))

theorem Trade.decay (hC : 0 ≤ C) (hc : 0 < c)
    (hb : ∀ t : ℝ, 1 ≤ t → b t ∈ Set.Icc (0:ℝ) 1)
    (hm : AntitoneOn b (Set.Ici 1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 2 ≤ T → b T ≤ D * exp (-κ * √(log T)) := by
  have hq : C/(1+C) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ScaleDecay.decay (by positivity) hq (le_max_of_le_right (by positivity))
    (hb 1 le_rfl).2 (h.step hC hc hb) hm

end Mbl.Counting.ScaleDecay
