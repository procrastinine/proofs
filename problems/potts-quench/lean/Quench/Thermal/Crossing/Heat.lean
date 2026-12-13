module

public import Quench.Thermal.TransferWeight

/-!
# From polynomial weight in finite windows to heat bounds
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

/-- Cumulative bounds are imposed only on finite sets of indices.
Several indices may carry the same energy and momentum. -/
def WindowGrowth {ι : Type*} (w e : ι → ℝ) (b : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ D : Finset ι,
    (∀ i ∈ D, e i ≤ H) → ∑ i ∈ D, w i ≤ C * (1+H)^b

namespace WindowGrowth

variable {ι : Type*} {w e : ι → ℝ} {s : ℝ}

def tail (b : ℝ) (n : ℕ) := ((n:ℝ)+2)^b * Real.exp (-n:ℝ)

theorem tail_nonneg (b : ℝ) (n : ℕ) : 0 ≤ tail b n := by unfold tail; positivity

theorem series (b : ℝ) : Summable (tail b) := by
  have h := (summable_nat_add_iff 2).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul ⌈b⌉₊ (r := (1:ℝ)) one_pos)
  refine (h.mul_right (Real.exp 2)).of_nonneg_of_le (tail_nonneg b) ?_
  intro n
  unfold tail
  push_cast
  rw [mul_assoc,← Real.exp_add,show -1*((n:ℝ)+2)+2 = -n by ring,← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.le_ceil b)) (Real.exp_pos _).le

theorem block (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i)
    (hC : 0 ≤ C) (h : ∀ H : ℝ, 1 ≤ H → ∀ D : Finset ι,
      (∀ i ∈ D, e i ≤ H) → ∑ i ∈ D, w i ≤ C * (1+H)^b)
    (hs : 0 < s) (hs' : s ≤ 1) (D : Finset ι) (n : ℕ)
    (hn : ∀ i ∈ D, ⌊s*e i⌋₊ = n) :
    (∑ i ∈ D, w i * Real.exp (-s*e i)) * s^b ≤ C * tail b n := by
  have hn' : 1 ≤ ((n:ℝ)+1)/s := (le_div_iff₀ hs).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hl (i : ι) (hi : i ∈ D) : e i ≤ ((n:ℝ)+1)/s := by
    rw [le_div_iff₀ hs,mul_comm,← hn i hi]
    exact (Nat.lt_floor_add_one _).le
  calc
    _ ≤ (∑ i ∈ D, w i) * Real.exp (-n:ℝ) * s^b := by
      rw [sum_mul D w]
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw i)) (by positivity)
      rw [neg_mul,neg_le_neg_iff,← hn i hi]
      exact Nat.floor_le (mul_nonneg hs.le (he i))
    _ ≤ C * (1+((n:ℝ)+1)/s)^b * Real.exp (-n:ℝ) * s^b := by
      gcongr
      exact h _ hn' _ hl
    _ = C * ((1+((n:ℝ)+1)/s)*s)^b * Real.exp (-n:ℝ) := by
      rw [Real.mul_rpow (by positivity) hs.le]
      ring
    _ ≤ _ := by
      unfold tail
      rw [← mul_assoc]
      gcongr
      rw [add_mul,div_mul_cancel₀ _ hs.ne']
      linarith

theorem heat (h : WindowGrowth w e b) (hb : 0 ≤ b)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Ioc (0:ℝ) 1,
      Summable (fun i => w i * Real.exp (-s*e i)) ∧
        (∑' i, w i * Real.exp (-s*e i)) * s^b ≤ K := by
  obtain ⟨C,hC,h⟩ := h
  have hk := (series b).mul_left C
  have h₀ (n : ℕ) := mul_nonneg hC (tail_nonneg b n)
  let K := ∑' n, C * tail b n
  refine ⟨K,tsum_nonneg h₀,?_⟩
  intro s hs
  let g (i : ι) := ⌊s*e i⌋₊
  have ht (D : Finset ι) : (∑ i ∈ D, w i * Real.exp (-s*e i)) * s^b ≤ K := by
    rw [← sum_fiberwise_of_maps_to (g := g) (t := D.image g)
      (fun i hi => mem_image_of_mem _ hi),sum_mul]
    refine le_trans (sum_le_sum (fun n _ => block hb hw he hC h hs.1 hs.2 _ n
      fun i hi => (mem_filter.mp hi).2)) (hk.sum_le_tsum _ fun n _ => h₀ n)
  have hsum : Summable (fun i => w i * Real.exp (-s*e i)) :=
    summable_of_sum_le (c := K/s^b) (fun i => mul_nonneg (hw i) (Real.exp_pos _).le)
      (fun D => (le_div_iff₀ (Real.rpow_pos_of_pos hs.1 b)).mpr (ht D))
  exact ⟨hsum,le_of_tendsto (hsum.hasSum.mul_const _) (.of_forall ht)⟩

end WindowGrowth

end Quench.Thermal
end
