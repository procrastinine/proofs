module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Renewal at a row with a single contact

Boundedness above and away from zero of the tilted crossing weight
implies normalization and a finite mean for the first return weights.
One-step returns control the squares of successive differences. This
allows a direct proof of convergence, including the free boundary factors.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology

namespace Monitored.Renewal

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), f j * g (n-j)
def total (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), f j
def tail (f : ℕ → ℝ) (n : ℕ) : ℝ := 1 - total f n

theorem conv_comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect (fun j => f j * g (n-j))]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  simp [Nat.sub_sub_self h, mul_comm]

theorem total_conv (f g : ℕ → ℝ) (n : ℕ) :
    total (conv f g) n = conv f (total g) n := by
  induction n with
  | zero => simp [total, conv]
  | succ n ih =>
    change (∑ j ∈ range (n+1+1), conv f g j) = _
    rw [sum_range_succ]
    change total (conv f g) n + _ = _
    rw [ih]
    unfold conv
    rw [sum_range_succ _ (n+1), sum_range_succ _ (n+1), ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [← mul_add, show n+1-i = n-i+1 by have := mem_range.mp hi; omega]
      simp only [total, sum_range_succ]
    · simp [total]

variable {u f : ℕ → ℝ} {c C : ℝ}

structure Law (u f : ℕ → ℝ) (c C : ℝ) : Prop where
  start : u 0 = 1
  none : f 0 = 0
  step : 0 < f 1
  pos (n) : 0 ≤ f n
  low : 0 < c
  bounds (n) : c ≤ u n ∧ u n ≤ C
  split (n) : u (n+1) = conv f u (n+1)

namespace Law

variable (h : Law u f c C)
include h

theorem nonneg (n : ℕ) : 0 ≤ u n := h.low.le.trans (h.bounds n).1

/-- The sum over the last renewal, obtained by summing over the first. -/
theorem last (n : ℕ) : conv (tail f) u n = 1 := by
  have e : total u n = 1 + total (conv f u) n := by
    induction n with
    | zero => simp [total, conv, h.none, h.start]
    | succ n ih =>
      unfold total at ih ⊢
      rw [sum_range_succ, sum_range_succ (conv f u), ih, h.split n, add_assoc]
  rw [conv_comm]
  simp only [conv, tail, mul_sub, mul_one, sum_sub_distrib]
  change total u n - conv u (total f) n = _
  rw [← total_conv, show conv u f = conv f u from funext (conv_comm u f)]
  linarith

theorem tail_nonneg (m : ℕ) : 0 ≤ tail f m := by
  by_contra! hm
  have hc := h.low
  obtain ⟨k, hk⟩ := exists_nat_gt ((m:ℝ) * C / (-(tail f m * c)))
  have hlt := (div_lt_iff₀ (neg_pos.mpr (mul_neg_of_neg_of_pos hm hc))).mp hk
  have eq := h.last (m+k)
  unfold conv at eq
  rw [show m+k+1 = m+(k+1) by omega, sum_range_add] at eq
  have a : (∑ i ∈ range m, tail f i * u (m+k-i)) ≤ m*C := by
    calc
      _ ≤ ∑ _i ∈ range m, C := by
        refine sum_le_sum fun i _ => ?_
        have ha : tail f i ≤ 1 :=
          sub_le_self _ (sum_nonneg fun j _ => h.pos j)
        exact (mul_le_of_le_one_left (h.nonneg _) ha).trans (h.bounds _).2
      _ = _ := by simp
  have b : (∑ i ∈ range (k+1), tail f (m+i) * u (m+k-(m+i))) ≤
      ((k:ℝ)+1) * (tail f m*c) := by
    calc
      _ ≤ ∑ _i ∈ range (k+1), tail f m * c := by
        refine sum_le_sum fun i _ => ?_
        have ha : tail f (m+i) ≤ tail f m := by
          apply sub_le_sub_left
          exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => h.pos j
        exact (mul_le_mul_of_nonneg_right ha (h.nonneg _)).trans
          (mul_le_mul_of_nonpos_left (h.bounds _).1 hm.le)
      _ = _ := by simp
  linarith [mul_neg_of_neg_of_pos hm hc]

theorem summable_tail : Summable (tail f) := by
  apply summable_of_sum_range_le h.tail_nonneg (c := 1 / c)
  intro n
  rw [le_div_iff₀ h.low, sum_mul]
  calc
    _ ≤ ∑ i ∈ range n, tail f i * u (n-i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.bounds _).1 (h.tail_nonneg i)
    _ ≤ conv (tail f) u n := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) fun j _ _ => mul_nonneg (h.tail_nonneg j) (h.nonneg _)
    _ = _ := h.last n

theorem total_le (n : ℕ) : total f n ≤ 1 :=
  sub_nonneg.mp (h.tail_nonneg n)

theorem normalized : HasSum f 1 := by
  have hf : Summable f := by
    refine summable_of_sum_range_le h.pos (c := 1) ?_
    intro n
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ n+1))
      fun i _ _ => h.pos i).trans (h.total_le n)
  have hl := hf.hasSum.tendsto_sum_nat
  have ha := h.summable_tail.tendsto_atTop_zero
  have hb := (tendsto_add_atTop_iff_nat 1).mpr hl
  have he : (∑' i, f i) = 1 := by
    have e := tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ)) |>.sub hb) ha
    linarith
  exact he ▸ hf.hasSum

theorem energy (n : ℕ) :
    f 1 * (u (n-1) - u n)^2 + u n ^ 2 ≤
      conv f (fun k => u k ^ 2) n + (if n = 0 then 1 else 0) := by
  cases n with
  | zero => simp [h.start, conv, h.none]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), add_zero]
    have hl := single_le_sum
      (f := fun i => f i * (u (n+1-i)-u (n+1))^2)
      (s := range (n+1+1)) (fun i _ => mul_nonneg (h.pos i) (sq_nonneg _))
      (a := 1) (by simp)
    have he :
        (∑ i ∈ range (n+1+1), f i * (u (n+1-i)-u (n+1))^2) =
        conv f (fun k => u k ^ 2) (n+1) - 2*u (n+1)*conv f u (n+1) +
          total f (n+1)*u (n+1)^2 := by
      unfold conv total
      rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [he, ← h.split] at hl
    nlinarith only [hl, mul_le_of_le_one_left (sq_nonneg (u (n+1))) (h.total_le (n+1))]

theorem increments : Summable (fun n => (u (n-1) - u n)^2) := by
  let g := fun n => u n ^ 2
  apply (summable_mul_left_iff h.step.ne').mp
  apply summable_of_sum_range_le (c := 1) (fun i => mul_nonneg h.step.le (sq_nonneg _))
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have ha := sum_le_sum (s := range (n+1)) fun j _ => h.energy j
    rw [sum_add_distrib, sum_add_distrib] at ha
    have hb : total (conv f g) n ≤ total g n := by
      rw [show conv f g = conv g f from funext (conv_comm f g), total_conv]
      exact sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (h.total_le _)
    have he : (∑ i ∈ range (n+1), if i = 0 then (1 : ℝ) else 0) = 1 := by simp
    rw [he] at ha
    change ∑ i ∈ range (n+1), _ + total g n ≤ total (conv f g) n + 1 at ha
    linarith

theorem shifts (j : ℕ) : Tendsto (fun n => u (n-j) - u n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => u (n-1) - u n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using
      h.increments.tendsto_atTop_zero.sqrt
  induction j with
  | zero => simp
  | succ j ih =>
    have hd : Tendsto (fun n : ℕ => n-j) atTop atTop :=
      tendsto_atTop.2 fun k => (eventually_ge_atTop (k+j)).mono fun _ hnk => by omega
    have he := (h1.comp hd).add ih
    simpa [Function.comp_def, Nat.sub_sub] using he

end Law

/-- Replace a slowly varying bounded factor by its value at the right endpoint. -/
theorem conv_approx (hf : ∀ i, 0 ≤ f i) (hs : Summable f)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ C)
    (hshift : ∀ j, Tendsto (fun n => u (n-j) - u n) atTop (𝓝 0)) :
    Tendsto (fun n => conv f u n - (∑' i, f i)*u n) atTop (𝓝 0) := by
  let T (n i : ℕ) := if i ≤ n then f i * u (n-i) else 0
  have bnd (n i : ℕ) : T n i ∈ Set.Icc (0:ℝ) (f i * C) := by
    unfold T
    split
    · exact ⟨mul_nonneg (hf i) (hu _).1, mul_le_mul_of_nonneg_left (hu _).2 (hf i)⟩
    · exact ⟨le_rfl, mul_nonneg (hf i) ((hu n).1.trans (hu n).2)⟩
  have ident (n : ℕ) : ∑' i, T n i = conv f u n := by
    rw [tsum_eq_sum (s := range (n+1)) (fun i hi => by
      simp [T, show ¬ i ≤ n by simp only [mem_range] at hi; omega])]
    exact sum_congr rfl fun i hi => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))
  have lim : Tendsto (fun n => ∑' i, (T n i - f i * u n)) atTop
      (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hs.mul_right C)
    · intro i
      have he := (hshift i).const_mul (f i)
      rw [mul_zero] at he
      exact he.congr' ((eventually_ge_atTop i).mono fun n hi => by
        simp [T, hi, mul_sub])
    · exact Eventually.of_forall fun n i => by
        rw [Real.norm_eq_abs, abs_le]
        have h0 := mul_nonneg (hf i) (hu n).1
        have h1 := mul_le_mul_of_nonneg_left (hu n).2 (hf i)
        constructor <;> linarith [(bnd n i).1, (bnd n i).2]
  rw [tsum_zero] at lim
  refine lim.congr (fun n => ?_)
  have ht : Summable (T n) := Summable.of_nonneg_of_le (fun i => (bnd n i).1)
    (fun i => (bnd n i).2) (hs.mul_right C)
  rw [ht.tsum_sub (hs.mul_right _), ident, tsum_mul_right]

theorem conv_limit {a : ℝ} (hf : ∀ i, 0 ≤ f i) (hs : Summable f)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ C) (hlim : Tendsto u atTop (𝓝 a)) :
    Tendsto (conv f u) atTop (𝓝 ((∑' i, f i) * a)) := by
  have hshift (j : ℕ) : Tendsto (fun n => u (n-j) - u n) atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ => n-j) atTop atTop :=
      tendsto_atTop.2 fun k => (eventually_ge_atTop (k+j)).mono fun _ hnk => by omega
    simpa [Function.comp_def] using (hlim.comp hd).sub hlim
  simpa using (conv_approx hf hs hu hshift).add (hlim.const_mul (∑' i, f i))

/-- A bounded positive renewal sequence with a one-step return converges. -/
theorem Law.limit (h : Law u f c C) :
    Tendsto u atTop (𝓝 (1 / ∑' i, tail f i)) := by
  have hp : 0 < ∑' i, tail f i := h.summable_tail.tsum_pos h.tail_nonneg 0
    (by simp [tail, total, h.none])
  have ha := conv_approx h.tail_nonneg h.summable_tail
    (fun i => ⟨h.nonneg i, (h.bounds i).2⟩) h.shifts
  have hb := ha.neg.div_const (∑' i, tail f i)
  rw [neg_zero, zero_div] at hb
  rw [← tendsto_sub_nhds_zero_iff]
  apply hb.congr
  intro n
  rw [h.last]
  field_simp
  ring

/-- Two free ends. The first and last single rows contribute the same
nonnegative weight. A uniform bound on the one-ended convolution suffices. -/
theorem Law.two_ends (h : Law u f c C) {l r : ℕ → ℝ} {K ρ : ℝ}
    (hl : ∀ j, 0 ≤ l j) (hk : ∀ n, conv l u n ≤ K)
    (hr : Tendsto r atTop (𝓝 0)) :
    Summable l ∧ Tendsto (fun n => r n + ρ * conv l (conv l u) n) atTop
      (𝓝 (ρ * (∑' i, l i)^2 / ∑' i, tail f i)) := by
  have hs : Summable l := by
    apply summable_of_sum_range_le hl (c := K / c)
    intro n
    rw [le_div_iff₀ h.low, sum_mul]
    calc
      _ ≤ ∑ i ∈ range n, l i * u (n-i) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.bounds _).1 (hl _)
      _ ≤ conv l u n := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun j _ _ => mul_nonneg (hl j) (h.nonneg _)
      _ ≤ _ := hk n
  refine ⟨hs, ?_⟩
  have h1 := conv_limit hl hs (fun i => ⟨h.nonneg i, (h.bounds i).2⟩) h.limit
  have hn (n : ℕ) : 0 ≤ conv l u n := sum_nonneg fun j _ => mul_nonneg (hl j) (h.nonneg _)
  have h2 := conv_limit hl hs (fun n => ⟨hn n, hk n⟩) h1
  convert hr.add (h2.const_mul ρ) using 2
  ring

end Monitored.Renewal
