module

public import Quench.Protocol.Trial

/-!
# Consistency of the sign experiment

The same probability bound controls every size. Consequently
the sample average tends to zero in probability exactly when
the two families agree in all separated equilibrium words.
The mesh resolution, the order cutoff and the number of trials
may diverge independently.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ : Type*} {l : Filter ι} {ε a b : ℝ} {R : ι → ℕ}

namespace Menu

variable (P : Menu ι ℝ)

def tail (i : ι) (a ε : ℝ) := P.expect i (fun x => if ε ≤ |x-a| then 1 else 0)

theorem tail_nonneg (i : ι) (a ε : ℝ) : 0 ≤ P.tail i a ε := by
  rw [tail]
  apply le_trans (P.expect_const i 0).symm.le
  exact P.expect_mono _ fun _ => by split <;> norm_num

theorem tail_le (i : ι) (a : ℝ) (hε : 0 < ε) :
    P.tail i a ε ≤ P.expect i (fun x => (x-a)^2) / ε^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hε),mul_comm,tail,← expect_scale]
  apply P.expect_mono
  intro j
  split
  · rename_i hj
    rw [mul_one,← sq_abs (P.point i j-a)]
    exact pow_le_pow_left₀ hε.le hj _
  rw [mul_zero]
  exact sq_nonneg _

theorem shift_tail (i : ι) (ha : |a| < ε/2) :
    P.tail i 0 ε ≤ P.tail i a (ε/2) := by
  apply P.expect_mono
  intro j
  have he := abs_sub_le (P.point i j) a 0
  rw [sub_zero,sub_zero] at he
  rw [sub_zero]
  split
  · rename_i hj
    rw [ite_eq_left (by linarith)]
  split <;> norm_num

theorem separate_tail (i : ι) (ha : ε ≤ |a|) :
    1 ≤ P.tail i 0 (ε/2) + P.tail i a (ε/2) := by
  rw [tail,tail,← expect_add]
  apply le_trans (P.expect_const i 1).symm.le
  apply P.expect_mono
  intro j
  have he := abs_sub_le a (P.point i j) 0
  rw [sub_zero,sub_zero,abs_sub_comm a] at he
  rw [sub_zero]
  split_ifs <;> linarith

def Concentrates (l : Filter ι) (R : ι → ℕ) (f : ι → ℝ) :=
  ∀ ε > 0, Tendsto (fun i => (P.average (R i)).tail i (f i) ε) l (𝓝 0)

theorem concentrates_mean (h : P.Bounded b) (hr : Tendsto R l atTop) :
    P.Concentrates l R P.mean := by
  intro δ hδ
  have hR : Tendsto (fun i => (R i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hr
  have ht := (hR.const_div_atTop (b^2)).div_const (δ^2)
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => tail_nonneg _ _ _ _) ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  exact ((P.average _).tail_le i _ hδ).trans
    (div_le_div_of_nonneg_right (average_error h hi i) (sq_nonneg _))

theorem concentrates_zero_iff (h : P.Bounded b) (hr : Tendsto R l atTop) :
    P.Concentrates l R (fun _ => 0) ↔ Tendsto P.mean l (𝓝 0) := by
  have ht := P.concentrates_mean h hr
  constructor
  · intro hf
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [((hf _ (half_pos hδ)).add (ht _ (half_pos hδ))).eventually_lt_const
      (show (0:ℝ)+0 < 1 by norm_num)] with i hi
    rw [Real.dist_eq,sub_zero]
    exact lt_of_not_ge fun he => hi.not_ge ((P.average _).separate_tail i he)
  intro hm δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht _ (half_pos hδ))
    (.of_forall fun _ => tail_nonneg _ _ _ _) ?_
  filter_upwards [Metric.tendsto_nhds.mp hm _ (half_pos hδ)] with i hi
  rw [Real.dist_eq,sub_zero] at hi
  exact (P.average _).shift_tail i hi

end Menu

variable [Fintype κ] [Nonempty κ] [l.NeBot] [l.IsCountablyGenerated]
    {T : ℝ} {N M : ι → ℕ}

theorem Family.sign_test_iff (A B : Family ι κ) (hT : 0 < T)
    (hn : Tendsto N l atTop) (hm : Tendsto M l atTop) (hr : Tendsto R l atTop) :
    (A.clockTrial B T N M).Concentrates l R (fun _ => 0) ↔
      Words l (fun i => A.data i - B.data i) := by
  rw [Menu.concentrates_zero_iff _ (A.trial_bound B T N M) hr,← A.clockError_iff B hT hn hm]
  have he : (A.clockTrial B T N M).mean = A.clockError B T N M := funext (A.trial_mean B)
  rw [he]

end Quench.Protocol
end
