module

public import Quench.Protocol.ThermalTrace

/-!
# Transport through an arbitrary number of switches

The balance within each step leaves only the change of field at a
switch and two endpoint fields. Maximizing the relative entropy
over the trajectory turns this into a sublinear scalar inequality.
No step length appears.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Finset

variable {D : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} {V : ℕ → ℝ}
    {n : ℕ} {b B K R : ℝ}

theorem switch_balance
    (h : ∀ i < n, D (i+1) + Y (i+1) (i+1) = D i + Y (i+1) i) :
    D n - D 0 = Y 0 0 - Y n n + ∑ i ∈ range n, (Y (i+1) i - Y i i) := by
  have hu := sum_range_sub (fun i => D i + Y i i) n
  have he : (∑ i ∈ range n, (D (i+1) + Y (i+1) (i+1) - (D i + Y i i))) =
      ∑ i ∈ range n, (Y (i+1) i - Y i i) := by
    exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi),add_sub_add_left_eq_sub]
  rw [he] at hu
  linarith

theorem entropy_at_switches
    (hb : 0 ≤ b) (ht : b < 1)
    (hd : ∀ i ≤ n, 0 ≤ D i) (h₀ : D 0 ≤ B)
    (h : ∀ i < n, D (i+1) + Y (i+1) (i+1) = D i + Y (i+1) i)
    (hr : 0 ≤ R) (hy : ∀ i ≤ n, |Y i i| ≤ R * (1+D i)^b)
    (hv : ∀ i < n, 0 ≤ V i)
    (hc : ∀ i < n, Y (i+1) i - Y i i ≤ V i * (1+D i)^b)
    (hk : (∑ i ∈ range n, V i) + 2*R ≤ K) :
    ∀ i ≤ n, D i ≤ entropyCap b B K := by
  obtain ⟨j,hj,hm⟩ := exists_max_image (range (n+1)) D ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hu (i) (hi : i ≤ n) : D i ≤ D j := hm i (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hp (i) (hi : i ≤ n) : (1+D i)^b ≤ (1+D j)^b :=
    Real.rpow_le_rpow (add_nonneg zero_le_one (hd i hi)) (by linarith [hu i hi]) hb
  have hr' (i) (hi : i ≤ n) : |Y i i| ≤ R * (1+D j)^b :=
    (hy i hi).trans (mul_le_mul_of_nonneg_left (hp i hi) hr)
  have hv' : 0 ≤ ∑ i ∈ range n, V i := sum_nonneg fun i hi => hv i (mem_range.mp hi)
  have hk' : 0 ≤ K := (by linarith : 0 ≤ (∑ i ∈ range n, V i) + 2*R).trans hk
  have hq := Real.rpow_nonneg (add_nonneg zero_le_one (hd j hj')) b
  have hs : (∑ i ∈ range j, (Y (i+1) i - Y i i)) ≤ (K-2*R) * (1+D j)^b := by
    calc
      _ ≤ ∑ i ∈ range j, V i * (1+D j)^b := by
        refine sum_le_sum fun i hi => ?_
        have hi' := lt_of_lt_of_le (mem_range.mp hi) hj'
        exact (hc i hi').trans (mul_le_mul_of_nonneg_left (hp i hi'.le) (hv i hi'))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (range_mono hj')
          (fun i hi _ => hv i (mem_range.mp hi))).trans (le_sub_iff_add_le.mpr hk)) hq
  intro i hi
  refine (hu i hi).trans (entropy_cap (hd j hj') ht hk' ?_)
  have he := switch_balance (D := D) (Y := Y) (n := j)
    (fun k hkj => h k (lt_of_lt_of_le hkj hj'))
  linarith [(le_abs_self (Y 0 0)).trans (hr' 0 (Nat.zero_le n)),
    (neg_le_abs (Y j j)).trans (hr' j hj')]

end Quench.Protocol
end
