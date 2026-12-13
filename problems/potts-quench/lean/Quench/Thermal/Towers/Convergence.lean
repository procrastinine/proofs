module

public import Quench.Thermal.Towers.Potential

/-!
# Convergence of the lower transition

Each bounded monotone observable converges in expectation from every
initial state. Summability of the deviations shows that all initial
states have the same limit. The invariant law then identifies it.
Single-state indicators are differences of monotone observables.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def spike (k i : ℕ) : ℝ := if i = k then 1 else 0
def lower (k i : ℕ) : ℝ := if i < k then 1 else 0

theorem spike_bound (k : ℕ) : Bound ones (spike k) := by
  apply bounded_of_le zero_le_one
  intro i
  unfold spike
  split <;> simp

theorem lower_bound (k : ℕ) : Bound ones (lower k) := by
  apply bounded_of_le zero_le_one
  intro i
  unfold lower
  split <;> simp

theorem lower_anti (k : ℕ) : Antitone (lower k) := by
  intro i j hij
  unfold lower
  split_ifs <;> first | omega | norm_num

theorem spike_anti : Antitone (spike 0) := by
  have he : spike 0 = lower 1 := by funext i; simp [spike,lower]
  rw [he]
  exact lower_anti 1

theorem spike_nonneg (i j : ℕ) : 0 ≤ spike i j := by unfold spike;split <;> simp

theorem spike_weight {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) : Bound w (spike k) := by
  refine Bound.of_nonneg (spike_nonneg k) (inv_pos.mpr (hw k)).le fun i => ?_
  unfold spike
  split
  · subst i; rw [inv_mul_cancel₀ (hw k).ne']
  exact (mul_pos (inv_pos.mpr (hw k)) (hw i)).le

namespace Offsets

variable (o : Offsets) {f g : ℕ → ℝ} {ν : Matrix}

theorem iter_nonneg (hf : ∀ i, 0 ≤ f i) (n i : ℕ) : 0 ≤ o.iter f n i := by
  induction n generalizing i with
  | zero => exact hf i
  | succ n ih => exact tsum_nonneg fun j => mul_nonneg (o.P_pos _ _).le (ih j)

theorem iter_sub (hf : Bound ones f) (hg : Bound ones g) (n i : ℕ) :
    o.iter (fun j => f j - g j) n i = o.iter f n i - o.iter g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hu := (o.P_bounded.map (o.iter_bounded hf n)).sum i
    have hv := (o.P_bounded.map (o.iter_bounded hg n)).sum i
    simp only [iter,act,ih,mul_sub]
    exact hu.tsum_sub hv

theorem iter_anti_limit (hf : Bound ones f) (ha : Antitone f) (i : ℕ) :
    Tendsto (fun n => o.iter f n i) atTop (𝓝 (o.mean f)) := by
  obtain ⟨C,hC,h⟩ := hf
  have hh : Bound ones f := ⟨C,hC,h⟩
  have hb (n j : ℕ) : |o.iter f n j| ≤ C :=
    o.iter_bound (fun j => by simpa [ones] using h j) n j
  let L := ⨅ n, o.iter f n 0
  have hz : Tendsto (fun n => o.iter f n 0) atTop (𝓝 L) := by
    refine tendsto_atTop_ciInf (o.iter_zero_anti hh ha) ⟨-C,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (abs_le.mp (hb n 0)).1
  have hl (j : ℕ) : Tendsto (fun n => o.iter f n j) atTop (𝓝 L) := by
    have hd := hz.sub (o.gapAt_summable hh ha j).tendsto_atTop_zero
    simpa only [gapAt,sub_sub_cancel,sub_zero] using hd
  have ht : Tendsto (fun n => o.mean (o.iter f n)) atTop (𝓝 (∑' j, o.law j * L)) := by
    refine tendsto_tsum_of_dominated_convergence (o.law_sum.summable.mul_right C)
      (fun j => (hl j).const_mul _) (.of_forall fun n j => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (o.law_pos j)]
    exact mul_le_mul_of_nonneg_left (hb n j) (o.law_pos _).le
  simp only [o.iter_mean hh,tsum_mul_right,o.law_sum.tsum_eq,one_mul] at ht
  have he : o.mean f = L := tendsto_nhds_unique tendsto_const_nhds ht
  rw [he]
  exact hl i

theorem iter_neg (f : ℕ → ℝ) (n i : ℕ) :
    o.iter (fun j => -f j) n i = -o.iter f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [iter,act,ih,mul_neg,tsum_neg]

theorem iter_mono_limit (hf : Bound ones f) (ha : Monotone f) (i : ℕ) :
    Tendsto (fun n => o.iter f n i) atTop (𝓝 (o.mean f)) := by
  have hh := o.iter_anti_limit (hf.mono (g := fun i => -f i) fun i => (abs_neg _).le)
    (fun _ _ hij => neg_le_neg (ha hij)) i
  simpa only [o.iter_neg,neg_neg,mean,mul_neg,tsum_neg] using hh.neg

theorem mean_spike (k : ℕ) : o.mean (spike k) = o.law k := by
  simp [mean,spike]

theorem iter_spike (k i : ℕ) :
    Tendsto (fun n => o.iter (spike k) n i) atTop (𝓝 (o.law k)) := by
  have hs : spike k = fun i => lower (k+1) i - lower k i := by
    funext i
    unfold spike lower
    split_ifs <;> first | omega | norm_num
  have ht := (o.iter_anti_limit (lower_bound (k+1)) (lower_anti _) i).sub
    (o.iter_anti_limit (lower_bound k) (lower_anti _) i)
  have he := ((o.mean_sum (lower_bound (k+1))).tsum_sub (o.mean_sum (lower_bound k))).symm
  rw [← o.mean_spike,hs]
  simp only [o.iter_sub (lower_bound _) (lower_bound _),mean,mul_sub]
  exact he ▸ ht

end Offsets

end Quench.Tower
end
