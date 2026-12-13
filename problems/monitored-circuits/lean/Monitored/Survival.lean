module

public import Monitored.Sampling

/-!
# Survival on consecutive slabs

If an intact connection spans two consecutive time intervals,
then each interval has a crossing even after wiring its own ends.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

variable {n k m t : ℕ} {a : Labels}

theorem barrier_true (hn : 0 < n) {x : Tape} (hx : ∀ r ∈ x, Allowed n k m r)
    (h : ∀ i < n, a i = true) : barrier n a (rows x) := by
  cases x with
  | nil => exact h
  | cons r x =>
    have hr := hx r (by simp)
    refine ⟨fun i hi => ?_,fun _ => true,fun i hi => h i (mem_range.mp (hr.2.1 hi)),
      all_true n (rows x) (rows_length x)⟩
    exact (h i (hr.1.2 i (List.mem_toFinset.mp hi))).trans
      (h _ (Nat.mod_lt _ hn)).symm

theorem barrier_extend (hn : 0 < n) {x y : Tape} (hy : ∀ r ∈ y, Allowed n k m r)
    (h : barrier n a (rows x)) : barrier n a (rows (x ++ y)) := by
  induction x generalizing a with
  | nil => exact barrier_true hn hy h
  | cons r x ih =>
    obtain ⟨hg,b,hw,hb⟩ := h
    exact ⟨hg,b,hw,ih hb⟩

theorem barrier_prepend (x : Tape) {y : Tape}
    (h : barrier n (fun _ => false) (rows y)) :
    barrier n (fun _ => false) (rows (x ++ y)) := by
  induction x with
  | nil => exact h
  | cons r x ih => exact ⟨fun _ _ => rfl,fun _ => false,fun _ _ => rfl,ih⟩

theorem crossing_append (hn : 0 < n) (x y : Tape) (hy : ∀ r ∈ y, Allowed n k m r) :
    crossing n (rows (x ++ y)) ≤ crossing n (rows x) * crossing n (rows y) := by
  change flag _ ≤ flag _ * flag _
  rw [← flag_and]
  by_cases he : spans n (rows (x++y))
  · rw [flag_true he, flag_true (show spans n (rows x) ∧ spans n (rows y)
      from ⟨fun h => he (barrier_extend hn hy h),fun h => he (barrier_prepend x h)⟩)]
  · rw [flag_false he]
    exact flag_nonneg _

theorem between (hn : 0 < n) (hm : m ≤ n) (k t : ℕ) :
    0 ≤ survival n k m t ∧ survival n k m t ≤ 1 := by
  rw [survival, rows_exact hn]
  exact ⟨(sample_const hn hm k t 0).symm.le.trans
    (sample_mono fun _ _ _ => flag_nonneg _),
    (sample_mono fun _ _ _ => flag_le _).trans_eq (sample_const hn hm k t 1)⟩

theorem submultiplicative (hn : 0 < n) (k m i j : ℕ) :
    survival n k m (i+j) ≤ survival n k m i * survival n k m j := by
  simp only [survival, rows_exact hn]
  rw [sample_append, mul_comm, ← sample_mul]
  apply sample_mono
  intro x _ _
  rw [mul_comm, ← sample_mul]
  exact sample_mono fun y _ h => crossing_append hn x y h

theorem decreasing (hn : 0 < n) (hm : m ≤ n) (k : ℕ) : Antitone (survival n k m) := by
  intro i j h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (submultiplicative hn k m i t).trans
    (mul_le_of_le_one_right (between hn hm k i).1 (between hn hm k t).2)

theorem by_blocks (hn : 0 < n) (hm : m ≤ n) (k u b : ℕ) :
    survival n k m (u*b) ≤ survival n k m u ^ b := by
  induction b with
  | zero => exact (between hn hm k _).2.trans_eq (pow_zero _).symm
  | succ b ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (submultiplicative hn _ _ _ _).trans
      (mul_le_mul_of_nonneg_right ih (between hn hm k u).1)

def mean (n k m : ℕ) := ∑' t, survival n k m t

theorem mean_bounds (hn : 0 < n) (hm : m ≤ n) {u : ℕ} {c : ℝ} (hc : 0 < c)
    (hu : c ≤ survival n k m u) (hu' : survival n k m u ≤ 1-c) :
    Summable (survival n k m) ∧ (u:ℝ)*c ≤ mean n k m ∧ mean n k m ≤ u/c := by
  have hp (t : ℕ) := (between hn hm k t).1
  have hpart (t : ℕ) : ∑ j ∈ range t, survival n k m j ≤ u/c := by
    let S := ∑ j ∈ range t, survival n k m j
    have hh : S ≤ u + (1-c)*S := by
      calc
        _ ≤ ∑ j ∈ range (u+t), survival n k m j :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hp i)
        _ ≤ (∑ _j ∈ range u, (1:ℝ)) + ∑ j ∈ range t, (1-c)*survival n k m j := by
          rw [sum_range_add]
          exact add_le_add (sum_le_sum fun i _ => (between hn hm k i).2)
            (sum_le_sum fun j _ => (submultiplicative hn k m u j).trans
              (mul_le_mul_of_nonneg_right hu' (hp j)))
        _ = _ := by simp [← mul_sum,S]
    rw [le_div_iff₀ hc]
    change S * c ≤ _
    linarith only [hh]
  have hsum := summable_of_sum_range_le hp hpart
  refine ⟨hsum,?_,hsum.tsum_le_of_sum_range_le hpart⟩
  calc
    _ = ∑ _j ∈ range u, c := by simp
    _ ≤ ∑ j ∈ range u, survival n k m j := sum_le_sum fun j hj =>
      hu.trans (decreasing hn hm k (mem_range.mp hj).le)
    _ ≤ _ := hsum.sum_le_tsum _ fun _ _ => hp _

open Filter Topology

/-- Linear critical lifetime from an independent square crossing
bound and the local pivotal estimate. Here m is the count left open. -/
theorem linear_time (a : Scales) (k m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, ∃ hn : 0 < n, m n ≤ n ∧ armTest n (k n) (m n) n a hn)
    (hbox : ∀ᶠ n in atTop, c ≤ bernoulliSurvival n (k n) (m n) n ∧
      bernoulliSurvival n (k n) (m n) n ≤ 1-c) :
    ∀ᶠ n in atTop, Summable (survival n (k n) (m n)) ∧
      (n:ℝ)*(c/2) ≤ mean n (k n) (m n) ∧ mean n (k n) (m n) ≤ n/(c/2) ∧
      ∀ b : ℕ, survival n (k n) (m n) (n*b) ≤ (1-c/2)^b := by
  have hh := (a.decay.bound_limit 4 (2*1)).eventually_lt_const (half_pos hc)
  filter_upwards [ht,hbox, compare a 1 (by decide), hh] with n h₁ h₂ h₃ h₄
  obtain ⟨hn,hm,he⟩ := h₁
  have hs := abs_le.mp ((h₃ hn _ _ _ hm (by simp) he).trans h₄.le)
  have hl : c/2 ≤ survival n (k n) (m n) n := by linarith
  have hu : survival n (k n) (m n) n ≤ 1-c/2 := by linarith
  obtain ⟨h₅,h₆,h₇⟩ := mean_bounds hn hm (half_pos hc) hl hu
  exact ⟨h₅,h₆,h₇,fun b => (by_blocks hn hm _ _ b).trans
    (pow_le_pow_left₀ (between hn hm (k n) n).1 hu _)⟩

end Cylinder

end Monitored.Row
