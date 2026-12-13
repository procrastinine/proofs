module

public import Quench.Response.Boundary
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Detecting the integer family in the neutral cylinder spectrum

For chiral offsets 0 and 2/5 the vacuum family has no chiral level 1.
We use a single antisymmetric Fourier test with exponents 9/5 and 13/8.
Its sums may involve both offsets. It annihilates the 2/5 family and
has a strict sign on every remaining pair except the vacuum.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace Quench.Neutral

/-- The positive frequency coefficient normalized at frequency zero. -/
def pos (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => pos d m * ((m:ℝ)+3/5) / ((m:ℝ)+3/5+d)

/-- Negative to positive frequency ratio, defined by the integration
by parts recurrence. -/
def ratio (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => ratio d m * (((m:ℝ)+2/5-d) * ((m:ℝ)+3/5+d)) /
             (((m:ℝ)+2/5) * ((m:ℝ)+3/5))

def high : ℝ := 9/5
def low : ℝ := 13/8

theorem pos_coeff {d : ℝ} (hd : 0 < d) (m : ℕ) : 0 < pos d m := by
  induction m with
  | zero => simp [pos]
  | succ m ih => rw [pos]; positivity

theorem high_pos (m : ℕ) : 0 < pos high m := pos_coeff (by norm_num [high]) m
theorem low_pos (m : ℕ) : 0 < pos low m := pos_coeff (by norm_num [low]) m

theorem ratio_neg (d : ℝ) (m : ℕ) (hd : 0 < d) :
    pos d (m + 1) * ratio d (m + 1) =
      pos d m * ratio d m * ((m:ℝ)+2/5-d) / ((m:ℝ)+2/5) := by
  rw [pos, ratio]
  field_simp

theorem exact_ratio (m : ℕ) :
    ratio high m = (((m:ℝ)+2/5) * ((m:ℝ)+7/5)) /
        (((m:ℝ)-2/5) * ((m:ℝ)-7/5)) := by
  induction m with
  | zero => norm_num [ratio]
  | succ m ih =>
    have h1 : (m:ℝ) - 2/5 ≠ 0 := by
      by_cases hz : m = 0
      · simp [hz]
      have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hz)
      linarith
    have h2 : (m:ℝ) - 7/5 ≠ 0 := by
      by_cases hz : m ≤ 1
      · interval_cases m <;> norm_num
      have h : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      linarith
    rw [ratio, ih, Nat.cast_succ, high]
    have h3 : (m:ℝ)+1-2/5 ≠ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
    have h4 : (m:ℝ)+1-7/5 ≠ 0 := by intro h; apply h1; linarith
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero h1 h2) (by positivity)) (mul_ne_zero h3 h4)]
    ring

theorem one_lt_high {m : ℕ} (hm : 2 ≤ m) : 1 < ratio high m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [exact_ratio, one_lt_div (mul_pos (by linarith) (by linarith))]
  linarith

theorem ratio_dec {d : ℝ} (hd : d = low ∨ d = high) :
    ∀ m n : ℕ, 2 ≤ m → m ≤ n → ratio d n ≤ ratio d m := by
  have hstep (m : ℕ) (hm : 2 ≤ m) (hr : 0 < ratio d m) :
      0 < ratio d (m+1) ∧ ratio d (m+1) ≤ ratio d m := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 0 < (m:ℝ) + 2/5 - d := by
      rcases hd with rfl | rfl <;> simp only [low, high] <;> linarith
    have hd' : 0 < d := by rcases hd with rfl | rfl <;> norm_num [high, low]
    rw [ratio]
    refine ⟨div_pos (mul_pos hr (mul_pos h1 (by positivity))) (by positivity),
      (div_le_iff₀ (by positivity)).mpr ?_⟩
    apply mul_le_mul_of_nonneg_left _ hr.le
    nlinarith
  have hp (m : ℕ) (hm : 2 ≤ m) : 0 < ratio d m := by
    induction m, hm using Nat.le_induction with
    | base => rcases hd with rfl | rfl <;> norm_num [ratio, high, low]
    | succ m hm ih => exact (hstep m hm ih).1
  intro m n hm hmn
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hstep n (hm.trans hn) (hp n (hm.trans hn))).2.trans ih

/-- A single axis needs an estimate beyond monotonicity. Up to
level seven we can compare exactly. From level eight on, the low
ratio has dropped below one forever. -/
theorem axis {m : ℕ} (hm : 2 ≤ m) :
    pos low m * (ratio low m - 1) < pos high m * (ratio high m - 1) := by
  by_cases h8 : m < 8
  · interval_cases m <;> norm_num [ratio, pos, high, low]
  have hr := ratio_dec (Or.inl (rfl : low = low)) 8 m (by decide) (le_of_not_gt h8)
  have h8' : ratio low 8 < 1 := by norm_num [ratio, low]
  exact lt_trans (mul_neg_of_pos_of_neg (low_pos m) (sub_neg.mpr (hr.trans_lt h8')))
    (mul_pos (high_pos m) (sub_pos.mpr (one_lt_high hm)))

theorem coeff_dec {m n : ℕ} (hmn : m ≤ n) :
    pos high n * pos low m ≤ pos high m * pos low n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n + 3 / 5 := by positivity
    have h := high_pos n
    have h' := low_pos n
    have hd : (0 : ℝ) < n + 3/5 + low := by unfold low; positivity
    simp only [pos]
    calc
      _ ≤ (pos high n * ((n:ℝ)+3/5) / ((n:ℝ)+3/5+low)) * pos low m :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hd
          (by unfold high low; linarith)) (low_pos _).le
      _ = pos high n * pos low m * (((n:ℝ)+3/5) / ((n:ℝ)+3/5+low)) := by ring
      _ ≤ pos high m * pos low n * (((n:ℝ)+3/5) / ((n:ℝ)+3/5+low)) :=
        mul_le_mul_of_nonneg_right ih (div_nonneg hn'.le hd.le)
      _ = _ := by ring

theorem ratio_lt {m : ℕ} (hm : 2 ≤ m) : ratio low m < ratio high m := by
  have h := coeff_dec (Nat.zero_le m)
  simp only [pos, mul_one, one_mul] at h
  apply lt_of_mul_lt_mul_left _ (low_pos m).le
  have h' := (axis hm).trans_le
    (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (one_lt_high hm).le))
  linarith

/-- The sign convention is chosen to make the test positive. -/
def defect (m n : ℕ) : ℝ :=
  pos high m * pos low n * (ratio high m - ratio low n)

def weight (m n : ℕ) : ℝ := defect m n + defect n m

theorem weight_comm (m n : ℕ) : weight m n = weight n m :=
  add_comm _ _

theorem weight_axis {m : ℕ} (hm : 2 ≤ m) : 0 < weight m 0 := by
  simp only [weight, defect, pos, ratio, one_mul, mul_one]
  linarith [axis hm]

theorem weight_ordered {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    0 < weight m n := by
  have hr := ratio_dec (Or.inr (rfl : high = high)) n m hn hm
  have h1 := mul_nonneg (sub_nonneg.mpr (coeff_dec hm)) (sub_nonneg.mpr hr)
  have h2 := mul_pos (mul_pos (high_pos m) (low_pos n)) (sub_pos.mpr (ratio_lt hn))
  have h3 := mul_pos (mul_pos (high_pos n) (low_pos m))
    (sub_pos.mpr (ratio_lt (hn.trans hm)))
  unfold weight defect
  linarith

theorem weight_pos {m n : ℕ} (hm : m ≠ 1) (hn : n ≠ 1) (hne : m ≠ 0 ∨ n ≠ 0) :
    0 < weight m n := by
  by_cases h : m = 0
  · rw [h, weight_comm]
    exact weight_axis (by omega)
  by_cases h' : n = 0
  · rw [h']
    exact weight_axis (by omega)
  rcases le_total n m with hmn | hmn
  · exact weight_ordered (by omega) hmn
  · rw [weight_comm]; exact weight_ordered (by omega) hmn

def term (C : ℕ → ℕ → ℝ) (m n : ℕ) := C m n * defect m n
def cut (C : ℕ → ℕ → ℝ) (k : ℕ) :=
  ∑ m ∈ range k, ∑ n ∈ range k, term C m n

theorem symmetrize {C : ℕ → ℕ → ℝ} (hs : ∀ m n, C m n = C n m) (k : ℕ) :
    ∑ m ∈ range k, ∑ n ∈ range k, C m n * weight m n = 2 * cut C k := by
  have h (m n : ℕ) : C m n * weight m n = term C m n + term C n m := by
    unfold term weight
    rw [mul_add, hs n m]
  simp only [h, sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← two_mul]
  rfl

/-- The symmetric nonnegative tower, potentially infinite, is reduced
to the vacuum by just one limiting equation. The coefficients do not
need a rate of growth here. -/
theorem exclude {C : ℕ → ℕ → ℝ} (hc : ∀ m n, 0 ≤ C m n)
    (hs : ∀ m n, C m n = C n m) (hole : ∀ n, C 1 n = 0)
    (h : Tendsto (cut C) atTop (𝓝 0))
    (m n : ℕ) (hne : m ≠ 0 ∨ n ≠ 0) : C m n = 0 := by
  have hp (i j : ℕ) : 0 ≤ C i j * weight i j := by
    by_cases hi : i = 1
    · simp [hi, hole]
    by_cases hj : j = 1
    · rw [hj, hs, hole, zero_mul]
    by_cases hne' : i ≠ 0 ∨ j ≠ 0
    · exact mul_nonneg (hc _ _) (weight_pos hi hj hne').le
    push Not at hne'
    simp [hne'.1, hne'.2, weight, defect, ratio, pos]
  have h' : C m n * weight m n ≤ 0 := by
    have ht := h.const_mul 2
    rw [mul_zero] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop m, eventually_gt_atTop n] with k hkm hkn
    rw [← symmetrize hs]
    refine (single_le_sum (f := fun j => C m j * weight m j)
      (fun i _ => hp m i) (mem_range.mpr hkn)).trans ?_
    exact single_le_sum (f := fun i => ∑ j ∈ range k, C i j * weight i j)
      (fun i _ => sum_nonneg (fun j _ => hp i j)) (mem_range.mpr hkm)
  by_cases hm : m = 1
  · rw [hm, hole]
  by_cases hn : n = 1
  · rw [hn, hs, hole]
  exact le_antisymm (nonpos_of_mul_nonpos_left h' (weight_pos hm hn hne)) (hc m n)

end Quench.Neutral
