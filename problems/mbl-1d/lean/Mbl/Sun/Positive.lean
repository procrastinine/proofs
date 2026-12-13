module

public import Mbl.Sun.Energy

/-!
# Persistence for a fixed spin in one realization

No bound on the coupling of the tracked spin is needed in this
deterministic result. The assumptions concern the summability of the
later interactions and the later longitudinal memory errors.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)
variable {ω : ℕ → ℝ}

theorem memory_pos (h : ω 0 ≠ 0) (n : ℕ) : 0 < C.memory n ω := by
  exact plateau_pos_of_energy_overlap ((C.run n).herm (take n ω))
    ((C.energy_overlap ω n).trans_ne h)

/-- A uniform lower bound once the distant fields contribute less
than the absolute value of the first field. -/
theorem memory_lower (hi : Summable fun n => C.increment n ω)
    (he : Summable fun k => C.fieldError k ω) {m n : ℕ} (hm : m ≤ n)
    (h : (∑' k, C.fieldError (k+m) ω) < |ω 0|) :
    ((|ω 0| - ∑' k, C.fieldError (k+m) ω) /
      (Real.sqrt (hsSq ((C.run m).H (take m ω))) +
        (∑' k, C.increment k ω) + 1))^2 ≤ C.memory n ω := by
  have hs := hi.sum_le_tsum (Finset.Ico m n) fun i _ => C.increment_nonneg i ω
  have ht : (∑ k ∈ Finset.Ico m n, C.fieldError k ω) ≤
      ∑' k, C.fieldError (k+m) ω := by
    rw [Finset.sum_Ico_eq_sub _ hm]
    have he' := he.sum_add_tsum_nat_add m
    have hle := he.sum_le_tsum (Finset.range n) fun i _ => C.fieldError_nonneg i ω
    linarith
  have hn : 0 ≤ ∑' k, C.increment k ω := tsum_nonneg fun k => C.increment_nonneg k ω
  have hp : 0 < Real.sqrt (hsSq ((C.run m).H (take m ω))) +
      (∑' k, C.increment k ω) + 1 := by positivity
  rw [← Real.le_sqrt' (div_pos (sub_pos.mpr h) hp), div_le_iff₀ hp, sub_le_iff_le_add]
  refine (C.energy_bound ω hm).trans (add_le_add ?_ ht)
  exact mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl hs).trans (le_add_of_nonneg_right (by norm_num))) (Real.sqrt_nonneg _)

/-- Strict positivity simultaneously at all finite volumes and after
passing to the thermodynamic limit before time averaging. -/
theorem positive_memory (h : ω 0 ≠ 0)
    (hi : Summable fun n => C.increment n ω)
    (he : Summable fun k => C.fieldError k ω) :
    ∃ d : ℝ, 0 < d ∧ (∀ n, d ≤ C.memory n ω) ∧
      d ≤ Average.weight (C.limit ω) ∧
      Tendsto (Average.mean (C.limit ω)) atTop (𝓝 (Average.weight (C.limit ω))) := by
  obtain ⟨m, hm⟩ := ((tendsto_sum_nat_add fun k => C.fieldError k ω).eventually
    (gt_mem_nhds (abs_pos.mpr h))).exists
  let b := ((|ω 0| - ∑' k, C.fieldError (k+m) ω) /
      (Real.sqrt (hsSq ((C.run m).H (take m ω))) + (∑' k, C.increment k ω) + 1))^2
  have hn : 0 ≤ ∑' k, C.increment k ω := tsum_nonneg fun k => C.increment_nonneg k ω
  have hp : 0 < b := sq_pos_of_pos (div_pos (sub_pos.mpr hm) (by positivity))
  obtain ⟨j,_,hj⟩ := (Finset.range (m+1)).exists_min_image (fun n => C.memory n ω)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
  let d := min (C.memory j ω) b
  have hd : 0 < d := lt_min (C.memory_pos h j) hp
  have hall (n : ℕ) : d ≤ C.memory n ω := by
    by_cases hmn : m ≤ n
    · exact (min_le_right _ _).trans (C.memory_lower hi he hmn hm)
    · exact (min_le_left _ _).trans (hj n (Finset.mem_range.mpr (by omega)))
  exact ⟨d, hd, hall, C.inherit_memory hi hd.le (Eventually.of_forall hall)⟩

end Mbl.Sun.Sequence.Chain
