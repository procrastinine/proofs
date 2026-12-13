module

public import Quench.Thermal.Towers.Drift

/-!
# A uniform bound on the sum of deviations

For a decreasing observable, subtract the expectation from the one
started at state zero. These deviations are nonnegative, vanish at
zero, and their next value is at most the transition applied to their
current value. Summing this recursion against the drift estimate
controls all partial sums, including those with only even times.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

open Finset
variable (o : Offsets) {r C : ℝ} {f : ℕ → ℝ}

def gapAt (f : ℕ → ℝ) (n i : ℕ) := o.iter f n 0 - o.iter f n i

theorem gapAt_nonneg (hf : Bound ones f) (ha : Antitone f) (n i : ℕ) :
    0 ≤ o.gapAt f n i :=
  sub_nonneg.mpr (o.iter_anti hf ha n (Nat.zero_le i))

theorem gapAt_sum (hf : Bound ones f) (n i : ℕ) :
    HasSum (fun j => o.P j i * o.gapAt f n j)
      (o.iter f n 0 - o.iter f (n+1) i) := by
  have hh := ((o.P_hasSum i).mul_right (o.iter f n 0)).sub
    ((o.P_bounded.map (o.iter_bounded hf n)).sum i).hasSum
  rw [one_mul] at hh
  exact hh.congr_fun fun j => mul_sub _ _ _

private theorem gapAt_step (hf : Bound ones f) (ha : Antitone f)
    {V : ℕ → ℝ} (i n : ℕ) (ht : Summable fun j => o.P j i * V j)
    (hd : 1 + act o.P V i ≤ V i) (hc : 0 ≤ C) (hu : o.gapAt f 0 i ≤ C)
    (ih : ∀ j, ∑ k ∈ range n, o.gapAt f k j ≤ C * V j) :
    ∑ k ∈ range (n+1), o.gapAt f k i ≤ C * V i := by
  rw [sum_range_succ']
  have he := hasSum_sum (s := range n) (fun k _ => o.gapAt_sum hf k i)
  have hb := hasSum_le (fun j => by
    rw [← Finset.mul_sum,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (ih j) (o.P_pos _ _).le) he (ht.hasSum.mul_left C)
  have hv : ∑ k ∈ range n, o.gapAt f (k+1) i ≤ C * act o.P V i := by
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) hb
    exact sub_le_sub (o.iter_zero_anti hf ha (Nat.le_succ k)) le_rfl
  exact (add_le_add hv hu).trans <| by
    simpa [mul_add,add_comm] using mul_le_mul_of_nonneg_left hd hc

theorem gapAt_bound (hr : r ∈ Ioo 0 o.γ) (hf : Bound ones f) (ha : Antitone f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i n, ∑ k ∈ range n, o.gapAt f k i ≤ A * o.v r i := by
  obtain ⟨V,hv,hw,hd⟩ := o.drift hr
  have hs := ((o.P_column (o.strip_pos hr)).map hw).sum
  obtain ⟨C,hC,hc⟩ := hf
  have he : Bound ones f := ⟨C,hC,hc⟩
  obtain ⟨B,hB,hb⟩ := hw
  have h2 : 0 ≤ 2*C := by positivity
  have h (n i : ℕ) : ∑ k ∈ range n, o.gapAt f k i ≤ 2*C * V i := by
    induction n generalizing i with
    | zero => simpa using mul_nonneg h2 (hv i)
    | succ n ih =>
      by_cases hi : i = 0
      · subst i
        simpa [gapAt] using mul_nonneg h2 (hv 0)
      have hh : o.gapAt f 0 i ≤ 2*C := by
        have h1 : |f 0| ≤ C := by simpa [ones] using hc 0
        have h2 : |f i| ≤ C := by simpa [ones] using hc i
        change f 0 - f i ≤ _
        linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]
      exact o.gapAt_step he ha i n (hs i) (hd i hi) h2 hh ih
  refine ⟨_,mul_nonneg h2 hB,fun i n => (h n i).trans ?_⟩
  rw [mul_assoc (2*C)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb i)) h2

theorem gapAt_summable (hf : Bound ones f) (ha : Antitone f) (i : ℕ) :
    Summable (fun n => o.gapAt f n i) := by
  obtain ⟨A,_,h⟩ := o.gapAt_bound (r := o.γ/2)
    ⟨half_pos o.γ_pos,half_lt_self o.γ_pos⟩ hf ha
  exact summable_of_sum_range_le (fun n => o.gapAt_nonneg hf ha n i) (h i)

theorem gapAt_even (hr : r ∈ Ioo 0 o.γ) (hf : Bound ones f) (ha : Antitone f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i n, ∑ k ∈ range n, o.gapAt f (2*k) i ≤ A * o.v r i := by
  obtain ⟨A,hA,h⟩ := o.gapAt_bound hr hf ha
  refine ⟨A,hA,fun i n => ?_⟩
  have hu : ∑ k ∈ range n, o.gapAt f (2*k) i ≤ ∑ k ∈ range (2*n), o.gapAt f k i := by
    let e : ℕ ↪ ℕ := ⟨fun n => 2*n,fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h⟩
    rw [← show ∑ k ∈ (range n).map e, o.gapAt f k i =
      ∑ k ∈ range n, o.gapAt f (2*k) i from sum_map _ _ _]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => o.gapAt_nonneg hf ha _ _)
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (by decide))
  exact hu.trans (h i _)

end Offsets

end Quench.Tower
end
