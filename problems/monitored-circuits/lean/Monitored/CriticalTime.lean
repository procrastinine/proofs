module

public import Monitored.RankTime
public import Monitored.Contiguity

/-!
# The dynamical exponent at the exact rounded gate and measurement budgets
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

open Filter Topology

def measurementLine (g : ℝ) := 1-exp (-g)

def live (g : ℝ) := keptBudget (measurementLine g)

/-- The two geometric hypotheses concern a square sample with independent
bonds at fixed probabilities. The comparison to the circuit includes both
floor functions, repeated draws, the unitaries and the measurement records. -/
theorem critical_time {g : ℝ} (hg : 0 < g)
    (h : Critical (measurementLine g) (exp (-g))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Type*) [Fintype D] [DecidableEq D], 2 ≤ Fintype.card D →
        (∀ R : Readout n D,
          LinearSurvival n c (rankSurvival R (gateBudget g n) (live g n))) ∧
        (∀ B : Matrix (Basis n D) (Fin 2) ℂ, B.conjTranspose * B = 1 →
          ∀ R : EncodedReadout n D,
            LinearSurvival n c (qubitSurvival B R (gateBudget g n) (live g n))) := by
  obtain ⟨D,hs⟩ := rounded_line hg
  obtain ⟨a,c,hc,ht,hb⟩ := h.inputs (D := D) (gateBudget g) (live g) hs
  refine ⟨c/2,half_pos hc,haar_linear_time a _ _ hc ?_ hb⟩
  filter_upwards [ht] with n hh
  obtain ⟨hn,he⟩ := hh
  exact ⟨hn,Nat.sub_le _ _,he⟩

theorem exponent_of_tails {F : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, LinearSurvival n c (F n)) :
    Tendsto (fun n => log (∑' t, F n t) / log n) atTop (𝓝 1) := by
  have hz := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (log c)
  have hl : Tendsto (fun n : ℕ => 1 + log c / log n) atTop (𝓝 1) := by
    simpa using hz.const_add 1
  have hu : Tendsto (fun n : ℕ => 1 - log c / log n) atTop (𝓝 1) := by
    simpa using hz.const_sub 1
  have hh : ∀ᶠ n : ℕ in atTop,
      1 + log c / log n ≤ log (∑' t, F n t) / log n ∧
      log (∑' t, F n t) / log n ≤ 1 - log c / log n := by
    filter_upwards [h,eventually_gt_atTop 1] with n hs hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hn'' : (0:ℝ) < n := one_pos.trans hn'
    have ha := log_pos hn'
    have hv := mul_pos hn'' hc
    have h1 := div_le_div_of_nonneg_right (Real.log_le_log hv hs.lower) ha.le
    have h2 := div_le_div_of_nonneg_right
      (Real.log_le_log (hv.trans_le hs.lower) hs.upper) ha.le
    rw [Real.log_mul hn''.ne' hc.ne',add_div,div_self ha.ne'] at h1
    rw [Real.log_div hn''.ne' hc.ne',sub_div,div_self ha.ne'] at h2
    exact ⟨h1,h2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hh.mono fun _ hh => hh.1) (hh.mono fun _ hh => hh.2)

/-- The local alphabet can vary arbitrarily with the circumference. -/
theorem z_one {g : ℝ} (hg : 0 < g) (h : Critical (measurementLine g) (exp (-g)))
    (D : ℕ → Type*) [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (hd : ∀ᶠ n : ℕ in atTop, 2 ≤ Fintype.card (D n))
    (R : ∀ n, Readout n (D n)) :
    Tendsto (fun n =>
      log (∑' t, rankSurvival (R n) (gateBudget g n) (live g n) t) / log n)
       atTop (𝓝 1) := by
  obtain ⟨c,hc,hs⟩ := critical_time hg h
  apply exponent_of_tails hc
  filter_upwards [hs,hd] with n hn hn'
  exact (hn (D n) hn').1 (R n)

theorem z_one_encoded {g : ℝ} (hg : 0 < g) (h : Critical (measurementLine g) (exp (-g)))
    (D : ℕ → Type*) [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    (hd : ∀ᶠ n : ℕ in atTop, 2 ≤ Fintype.card (D n))
    (B : ∀ n, Matrix (Basis n (D n)) (Fin 2) ℂ)
    (hB : ∀ᶠ n : ℕ in atTop, (B n).conjTranspose * (B n) = 1)
    (R : ∀ n, EncodedReadout n (D n)) :
    Tendsto (fun n =>
      log (∑' t, qubitSurvival (B n) (R n) (gateBudget g n) (live g n) t) / log n)
       atTop (𝓝 1) := by
  obtain ⟨c,hc,hs⟩ := critical_time hg h
  apply exponent_of_tails hc
  filter_upwards [hs,hd,hB] with n hn hn' hi
  exact (hn (D n) hn').2 (B n) hi (R n)

end Cylinder

end Monitored.Row
