module

public import Mbl.Heisenberg.Interpretation.Counts
public import Mbl.Heisenberg.Interpretation.Variation

/-!
# Probability laws for overturned spins

The finite law is exactly the Born distribution of the number of
overturned spins. On the infinite line this distribution is the limit
in total variation along all finite exhaustions.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

variable (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t : ℝ)

def wallLaw : Measure ℕ :=
  (Wall.finite Λ W ω x t).law

def lineWallLaw : Measure ℕ :=
  (Wall.line W ω x t).law

instance wallLaw_probability : IsProbabilityMeasure (wallLaw Λ W ω x t) := by
  unfold wallLaw
  infer_instance

instance lineWallLaw_probability : IsProbabilityMeasure (lineWallLaw W ω x t) := by
  unfold lineWallLaw
  infer_instance

theorem wallTail_eq_measure (a : ℝ) :
    wallTail Λ W ω x t a = (wallLaw Λ W ω x t).real {n : ℕ | a ≤ (n:ℝ)} :=
  (Wall.finite Λ W ω x t).value a

theorem lineWallTail_eq_measure (a : ℝ) :
    lineWallTail W ω x t a = (lineWallLaw W ω x t).real {n : ℕ | a ≤ (n:ℝ)} :=
  (Wall.line W ω x t).value a

lemma wallLaw_atom (n : ℕ) :
    (wallLaw Λ W ω x t).real {n} =
    ∑ s : Config Λ, if overturned Λ x s = n then
      Complex.normSq (propagator (H Λ W ω) (-t) s (wall Λ x)) else 0 := by
  rw [wallLaw,(Wall.finite Λ W ω x t).atom,Wall.jump,wallTail,wallTail,
    ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [overturned_eq,Nat.cast_le]
  split_ifs <;> first | omega | simp

open scoped Classical in
theorem wallLaw_born (A : Set ℕ) :
    (wallLaw Λ W ω x t).real A =
    ∑ s : Config Λ, if overturned Λ x s ∈ A then
      Complex.normSq (propagator (H Λ W ω) (-t) s (wall Λ x)) else 0 := by
  let N := Λ.card+1
  have he : wallTail Λ W ω x t N = 0 := Wall.no_larger _ _ _ _ _ _ (Nat.lt_succ_self _)
  have hf := Wall.finite Λ W ω x t
  have hz : hf.law.real (A \ ↑(range N)) = 0 :=
    le_antisymm ((hf.tail_le A N).trans_eq he) measureReal_nonneg
  rw [wallLaw,hf.partial_mass A N,hz,add_zero]
  have hc (n : ℕ) :
      A.indicator (Wall.jump (wallTail Λ W ω x t)) n =
      ∑ s : Config Λ, if overturned Λ x s = n then
        (if overturned Λ x s ∈ A then
          Complex.normSq (propagator (H Λ W ω) (-t) s (wall Λ x)) else 0)
          else 0 := by
    rw [Set.indicator,← hf.atom,show hf.law = wallLaw Λ W ω x t from rfl,wallLaw_atom]
    by_cases hn : n ∈ A
    · rw [ite_eq_left hn]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : overturned Λ x s = n <;> simp [hs,hn]
    · rw [ite_eq_right hn]
      symm
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : overturned Λ x s = n <;> simp [hs,hn]
  simp_rw [hc]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (overturned Λ x s)
    (mem_range.mpr (Nat.lt_succ_of_le (overturned_le Λ x s)))]
  · simp
  · exact fun i _ hi => ite_eq_right (Ne.symm hi)

/-- The limit is uniform in the event, for each field and each time. -/
theorem lineWallLaw_limit :
    TendstoUniformly (fun Γ => (wallLaw Γ W ω x t).real) (lineWallLaw W ω x t).real atTop :=
  (Wall.line W ω x t).convergence (fun Γ => Wall.finite Γ W ω x t)
    (wallTail_tendsto W ω x t)

end Mbl.Heisenberg
