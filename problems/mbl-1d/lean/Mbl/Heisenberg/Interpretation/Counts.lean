module

public import Mbl.Heisenberg.Interpretation.TailLaw
public import Mbl.Localization.Polarization

/-!
# Tightness of the wall measurement

The loss in the up-spin count is the nonnegative integer counting
down spins on the left. Unitarity normalizes the finite measurement.
At each fixed time the error in replacing the line by a box is uniform
over all thresholds, so no probability escapes to infinity.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

/-- Number of down spins on the initially up side. -/
def overturned (Λ : Finset ℤ) (x : ℤ) (s : Config Λ) : ℕ :=
  ∑ i : ↥Λ, if i.val ≤ x ∧ s i = false then 1 else 0

lemma overturned_eq (Λ : Finset ℤ) (x : ℤ) (s : Config Λ) :
    count Λ x (wall Λ x) - count Λ x s = (overturned Λ x s : ℝ) := by
  rw [count,count,← sum_sub_distrib,overturned,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ x <;> cases s i <;> simp [wall,hi]

lemma overturned_le (Λ : Finset ℤ) (x : ℤ) (s : Config Λ) : overturned Λ x s ≤ Λ.card := by
  have he : ∑ _i : ↥Λ, (1:ℕ) = Λ.card := by simp
  exact (sum_le_sum (fun i _ => by split <;> simp)).trans_eq he

namespace Wall

variable (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t : ℝ)

lemma no_larger (n : ℕ) (hn : Λ.card < n) : wallTail Λ W ω x t n = 0 := by
  unfold wallTail
  refine sum_eq_zero fun s _ => ?_
  rw [overturned_eq,ite_eq_right]
  exact not_le.mpr (by exact_mod_cast (overturned_le Λ x s).trans_lt hn)

lemma finite : Tail (wallTail Λ W ω x t) := by
  constructor
  · intro a b hab
    refine sum_le_sum fun i _ => ?_
    split_ifs with hb ha ha
    · exact le_rfl
    · exact (ha (hab.trans hb)).elim
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · simp only [wallTail,overturned_eq,Nat.cast_nonneg,ite_true]
    rw [← Mbl.Localization.column_mass,
      (Unitary.mem_iff.mp (propagator_unitary (H_selfAdjoint _ _ _) _)).1,
      Matrix.one_apply_eq,Complex.one_re]
  · intro a
    refine sum_congr rfl fun i _ => ?_
    simp only [overturned_eq,Nat.cast_le,Nat.ceil_le]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop Λ.card] with n hn
    exact (no_larger _ _ _ _ _ n hn).symm

lemma line : Tail (lineWallTail W ω x t) := by
  constructor
  · intro a b hab
    exact le_of_tendsto_of_tendsto' (wallTail_tendsto W ω x t b)
      (wallTail_tendsto W ω x t a) (fun Γ => (finite Γ W ω x t).antitone hab)
  · exact tendsto_nhds_unique (wallTail_tendsto W ω x t 0)
      (tendsto_const_nhds.congr (fun Γ => (finite Γ W ω x t).unit.symm))
  · intro a
    exact tendsto_nhds_unique (wallTail_tendsto W ω x t a)
      ((wallTail_tendsto W ω x t (⌈a⌉₊:ℝ)).congr
        (fun Γ => ((finite Γ W ω x t).rounded a).symm))
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (8 * Real.exp (8*|t|))
    rw [mul_zero] at h
    obtain ⟨d,hd⟩ := (h.eventually (gt_mem_nhds hε)).exists
    let Γ := Icc (x-d) (x+1+d)
    filter_upwards [eventually_gt_atTop Γ.card] with n hn
    have he := wallTail_error W ω x t n d (Γ := Γ) Subset.rfl
    rw [no_larger _ _ _ _ _ n hn,zero_sub,abs_neg] at he
    rw [Real.dist_eq,sub_zero]
    exact he.trans_lt hd

end Wall

end Mbl.Heisenberg
