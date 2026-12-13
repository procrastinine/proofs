import Gacs.ScoreGate

/-!
# A bound for any family of readout witnesses

The final event can be a union over witnesses. Its probability is the
squared norm of the selected part of the actual final state. The estimate
uses the entropy of the covers and the largest total charge of one witness.
-/

open Real Gacs.Hybrid

noncomputable section

namespace Gacs.Smooth

variable {ι κ Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Observables on successive cuts, with the tests touched by the current
operation cleared in `before` and `after`. -/
structure Scores (c : Circuit (Ket Ω)) (N : ℕ) (C : Cover ι κ) where
  raw : ℕ → Ω → ι → ℝ
  before : ℕ → Ω → ι → ℝ
  after : ℕ → Ω → ι → ℝ
  gap_in : ∀ o < N, ∀ a, Gap C.family (C.count o) (raw o a) (before o a)
  gap_out : ∀ o < N, ∀ b, Gap C.family (C.count o) (raw (o+1) b) (after o b)
  actual : ∀ o < N, ∀ a b, Entry (c.actual o) a b → after o b = before o a
  ideal : ∀ o < N, ∀ a b, Entry (c.ideal o) a b → after o b = before o a ∧
    ∀ i ∈ C.family, raw (o+1) b i ≤ raw o a i

namespace Scores

variable {c : Circuit (Ket Ω)} {N : ℕ} {C : Cover ι κ} (r : Scores c N C)

def toll (C : Cover ι κ) (u w : ℕ → ℝ) (o : ℕ) :=
  payment (C.count o) (C.charge o) (u o) (w o)

theorem accumulate (v : Ket Ω) {A : ℝ} {J : ℕ} {f : Form ι}
    (hf : C.Good A J C.family f) {s : ℝ} (hs : 0 < s)
    (hJ : ∀ o < N, C.level o < J ∧ s ≤ C.t (C.level o))
    (u w : ℕ → ℝ) (hu : ∀ o < N, 0 ≤ u o) (hw : ∀ o < N, 0 ≤ w o)
    (huw : ∀ o < N, (c.cost o:ℝ)^2 * (1+u o) ≤ w o*u o)
    (n : ℕ) (hn : n ≤ N) (z : ι → ℝ) :
    score (c.run ∅ ∅ v n) (fun a => f.potential s (r.raw n a + z)) ≤
      score v (fun a => f.potential s
        (r.raw 0 a + (z + ∑ o ∈ Finset.range n, toll C u w o))) := by
  induction n generalizing z with
  | zero => simp [Circuit.run]
  | succ n ih =>
    have hp := (hf.pays n (hJ n hn).1).reduce hs (hJ n hn).2
    have h := one_gate c n (c.run ∅ ∅ v n) f C.family hf.support hs
      (C.count n) (C.charge n) hp (u n) (w n) (hu n hn) (hw n hn) (huw n hn)
      (fun i => r.raw n i + z) (fun j => r.raw (n+1) j + z)
      (fun i => r.before n i + z) (fun j => r.after n j + z)
      (fun i => (r.gap_in n hn i).offset z)
      (fun j => (r.gap_out n hn j).offset z)
      (fun i j h => congrArg (· + z) (r.actual n hn i j h))
      (fun i j h => ⟨congrArg (· + z) (r.ideal n hn i j h).1,
        fun k hk => add_le_add_left ((r.ideal n hn i j h).2 k hk) (z k)⟩)
    simp only [Circuit.run, Circuit.gate, Finset.notMem_empty, ite_false]
    refine h.trans ?_
    simp only [Finset.sum_range_succ, add_assoc]
    rw [add_comm (∑ o ∈ Finset.range n, toll C u w o)]
    simpa only [add_assoc, toll] using ih (by omega) (z + toll C u w n)

/-- Probability of a high-scoring witness after all the gates. -/
theorem witness (v : Ket Ω) (hv : ‖v‖ ≤ 1)
    (hi : ∀ a, v a ≠ 0 → ∀ i ∈ C.family, r.raw 0 a i = 0)
    {A : ℝ} (hA : 0 < A) {J : ℕ} (hne : C.family.Nonempty)
    {s : ℝ} (hs : 0 < s) (hJ : ∀ o < N, C.level o < J ∧ s ≤ C.t (C.level o))
    (u w : ℕ → ℝ) (hu : ∀ o < N, 0 ≤ u o) (hw : ∀ o < N, 0 ≤ w o)
    (huw : ∀ o < N, (c.cost o:ℝ)^2 * (1+u o) ≤ w o*u o)
    {b : ℝ} (hb : ∀ i ∈ C.family, ∑ o ∈ Finset.range N, toll C u w o i ≤ b)
    (B : Set Ω) {l : ℝ} (he : ∀ a ∈ B, ∃ i ∈ C.family, l ≤ r.raw N a i) :
    ‖select B (c.run ∅ ∅ v N)‖^2 ≤ exp (s*(b + C.entropy A J - l)) := by
  classical
  obtain ⟨f,hf⟩ := C.tree hA J (Finset.Subset.refl C.family) hne
  let cost := ∑ o ∈ Finset.range N, toll C u w o
  have h := r.accumulate v hf hs hJ u w hu hw huw N le_rfl 0
  simp only [add_zero, zero_add] at h
  let y := c.run ∅ ∅ v N
  have hin : score v (fun a => f.potential s (r.raw 0 a + cost)) ≤
      exp (s*(b+C.entropy A J)) := by
    let Z := exp (s*(b+C.entropy A J))
    refine le_trans (b := score v (fun _ => Z)) ?_ ?_
    · apply Finset.sum_le_sum
      intro a _
      by_cases hz : v a = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply hf.le
      intro i h'
      simp only [Pi.add_apply, hi a hz i h', zero_add, cost, Finset.sum_apply]
      exact hb i h'
    · rw [score_const]
      exact mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ (norm_nonneg _) hv)
  have hout : exp (s*l) * ‖select B y‖^2 ≤ score y (fun a => f.potential s (r.raw N a)) := by
    rw [← score_indicator, ← score_mul]
    apply score_mono
    intro a
    by_cases ha : a ∈ B
    · obtain ⟨i,hi',hl⟩ := he a ha
      rw [Set.indicator_of_mem ha, mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl.trans (hf.ge _ i hi')) hs.le)
    · simp only [Set.indicator_of_notMem ha, mul_zero]
      exact (exp_pos _).le
  rw [mul_sub, exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  exact hout.trans (h.trans hin)

end Scores
end Gacs.Smooth
