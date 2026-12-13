import Kpz.Profile.ScatterCellEnvelope

/-!
# Signed momentum and frequency densities

The same majorant controls the two densities and N times their
difference. This allows one Poisson law to be used at every value of N
with the classical and quantum marks selected by separate thresholds.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

def quantum (C : Cutoff) (d a : ℕ) (ε N x t r v : ℝ) :=
  x * scaledWeight C d a 0 ε N r v + t * scaledWeight C d a 1 ε N r v

def classical (C : Cutoff) (d : ℕ) (ε x t r v : ℝ) :=
  x * continuumWeight C d 0 ε r v + t * continuumWeight C d 1 ε r v

variable {C : Cutoff} {d a : ℕ} {ε N B r : ℝ}

lemma off_support (C : Cutoff) (d a : ℕ)
    (he : 0 < ε) (hn : 0 < N) (hm : 4 ≤ ε * N) (hr : r ∉ band ε N) (x t v : ℝ) :
    quantum C d a ε N x t r v = 0 ∧ classical C d ε x t r v = 0 := by
  obtain ⟨hq, hc⟩ := off_band C d a 0 he hn hm hr v
  obtain ⟨hq', hc'⟩ := off_band C d a 1 he hn hm hr v
  simp [quantum, classical, hq, hq', hc, hc']

lemma measurable_quantum (C : Cutoff) (d a : ℕ) (ε N x t : ℝ) :
    Measurable (fun p : ℝ × ℝ => quantum C d a ε N x t p.1 p.2) :=
  ((measurable_scaledWeight C d a 0 ε N).const_mul x).add
    ((measurable_scaledWeight C d a 1 ε N).const_mul t)

lemma measurable_classical (C : Cutoff) (hd : 1 ≤ d) (he : 0 < ε) (x t : ℝ) :
    Measurable (fun p : ℝ × ℝ => classical C d ε x t p.1 p.2) :=
  ((measurable_continuumWeight C hd 0 he).const_mul x).add
    ((measurable_continuumWeight C hd 1 he).const_mul t)

lemma measurable_envelope (B ε x t : ℝ) :
    Measurable (fun p : ℝ × ℝ => envelope B ε x t p.1 p.2) := by
  exact ((measurable_tail.comp measurable_snd).const_mul _).indicator
    (measurable_fst (show MeasurableSet (slab ε) from measurableSet_Icc))

namespace Bounds

variable {j : Fin 2} (b : Bounds (weighted C d a j) B)
  (hd : 1 ≤ d) (ha : 1 ≤ a) (he : 0 < ε) (hu : ε < 1/4) (hn : 0 < N) (hm : 4 ≤ ε * N)

include b he hu

lemma coarse (v : ℝ) :
    2 * B / (ε + |v|) ^ (4 + j.val) ≤ 4 * B / ε ^ 6 * tail v := by
  have hb := b.positive
  refine (tail_div (show 0 ≤ 2 * B by positivity) he hu j v).trans ?_
  have hp := tail_pos v
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply div_le_div₀ (by positivity) (by linarith) (by positivity)
  exact pow_le_pow_of_le_one he.le (by linarith) (by decide)

include hn hm in
lemma coarse_scaled (r v : ℝ) :
    |scaledWeight C d a j ε N r v| ≤ 4 * B / ε ^ 6 * tail v :=
  (b.scaled_bound he hn hm r v).trans (b.coarse he hu v)

include hd ha in
lemma coarse_classical (r v : ℝ) :
    |continuumWeight C d j ε r v| ≤ 4 * B / ε ^ 6 * tail v := by
  refine (b.continuum_bound hd ha he r v).trans (le_trans ?_ (b.coarse he hu v))
  exact div_le_div_of_nonneg_right (by linarith [b.positive]) (by positivity)

include hd ha hn hm in
lemma coarse_error (r v : ℝ) :
    |scaledWeight C d a j ε N r v - continuumWeight C d j ε r v| ≤
      4 * B / ε ^ 6 * tail v / N := by
  have hb := b.positive
  refine (b.scaled_error hd ha he hn hm r v).trans ?_
  refine (tail_div (show 0 ≤ 4 * B / (ε * N) by positivity) he hu j v).trans_eq ?_
  ring

end Bounds

end Kpz.Profile.Scatter.Cell
