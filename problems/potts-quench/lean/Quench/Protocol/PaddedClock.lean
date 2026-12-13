module

public import Quench.Protocol.TimeGrid

/-!
# The common duration of the sampled protocols

For a train of n slots, reserve one further slot for free
evolution. Use the same positive tick length in every slot.
The final free duration is also a positive integer multiple
of this tick and makes the total time exactly T.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {n k : ℕ} {T : ℝ} {κ : Type*}

def paddedTimes (T : ℝ) (u : Angles n) := appendTime u (T-∑ j, u j)

theorem padded_total (T : ℝ) (u : Angles n) : ∑ j, paddedTimes T u j = T := by
  rw [paddedTimes,duration_appendTime,add_sub_cancel]

theorem timeCube_sum (hT : 0 < T) {u : Angles n} (hu : u ∈ timeCube (width T n) n) :
    (∑ j, u j) < T := by
  have hw := width_pos hT n
  have he : (∑ _j : Fin n, width T n) = node T n n := by simp [node]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu.2 j)
  refine ht.trans_lt (he.trans_lt ?_)
  apply lt_of_lt_of_eq _ (node_last T n)
  apply (mul_lt_mul_iff_left₀ hw).mpr
  exact_mod_cast Nat.lt_succ_self n

theorem ticks_sum (T : ℝ) (a : Fin n → Fin (k+1)) :
    ∑ j, ticks T k a j = node T k (∑ j, ((a j).val+1)) := by
  simp only [ticks,node,Nat.cast_sum,Finset.sum_mul]

theorem ticks_total (T : ℝ) (n k : ℕ) :
    node (width T n) k ((n+1)*(k+1)) = T := by
  simp only [node,width,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field

theorem padded_ticks (T : ℝ) (a : Fin n → Fin (k+1)) (j : Fin (n+1)) :
    ∃ p : ℕ, 0 < p ∧
      paddedTimes T (ticks (width T n) k a) j = node (width T n) k p := by
  cases j using Fin.lastCases with
  | cast i => exact ⟨_,Nat.succ_pos (a i).val,by simp [paddedTimes,appendTime,ticks]⟩
  | last =>
    have hd : (∑ j, ((a j).val+1)) ≤ n*(k+1) := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (show (a j).val + 1 ≤ k+1 from (a j).isLt)))
    have he : (∑ j, ((a j).val+1)) < (n+1)*(k+1) := by
      rw [Nat.add_mul,one_mul]
      omega
    refine ⟨_,Nat.sub_pos_of_lt he,?_⟩
    simp only [paddedTimes,appendTime,Fin.snoc_last,ticks_sum]
    rw [sub_eq_iff_eq_add,← node_add,Nat.sub_add_cancel he.le,ticks_total]

theorem Arcs.dilation_mem {m : ℕ} (S : Arcs m) (a : Fin m → κ)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) (width T (2*m))) :
    (fun j => s*S.lengths a j) ∈ timeCube (width T (2*m)) (2*m) := by
  have hp := (S.segments a).nonnegative
  refine ⟨fun j => mul_nonneg hs.1.le (hp j),fun j => ?_⟩
  exact (mul_le_of_le_one_right hs.1.le ((Finset.single_le_sum (fun i _ => hp i)
    (Finset.mem_univ j)).trans (S.terminal a).margin.le)).trans hs.2.le

end Quench.Protocol
end
