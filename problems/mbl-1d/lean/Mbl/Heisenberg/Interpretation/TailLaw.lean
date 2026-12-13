module

public import Mbl.Heisenberg.Locality.Wall
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# From a count tail to its probability law

A decreasing tail on the nonnegative integers defines a probability
mass function when it starts at one and tends to zero. The jump at
each count is its mass, including the jump at zero.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace Wall

structure Tail (f : ℝ → ℝ) : Prop where
  antitone : Antitone f
  unit : f 0 = 1
  rounded : ∀ a : ℝ, f a = f (⌈a⌉₊ : ℝ)
  vanishes : Tendsto (fun n : ℕ => f n) atTop (𝓝 0)

def jump (f : ℝ → ℝ) (n : ℕ) : ℝ := f n - f ((n+1:ℕ):ℝ)

namespace Tail

variable {f : ℝ → ℝ} (h : Tail f)
include h

lemma jump_nonneg (n : ℕ) : 0 ≤ jump f n :=
  sub_nonneg.mpr (h.antitone (by exact_mod_cast Nat.le_succ n))

lemma sum_one : HasSum (jump f) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg h.jump_nonneg]
  have e (n : ℕ) : ∑ i ∈ range n, jump f i = 1 - f n := by
    simpa only [jump,Nat.cast_zero,h.unit] using sum_range_sub' (fun i : ℕ => f i) n
  simp only [e]
  simpa only [sub_zero] using (tendsto_const_nhds (x := 1)).sub h.vanishes

def mass (h : Tail f) : PMF ℕ := by
  refine ⟨fun n => ENNReal.ofReal (jump f n),?_⟩
  have he : ∑' n, ENNReal.ofReal (jump f n) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg h.jump_nonneg h.sum_one.summable,
      h.sum_one.tsum_eq,ENNReal.ofReal_one]
  exact he ▸ CompleteLattice.summable.hasSum

def law (h : Tail f) : Measure ℕ := h.mass.toMeasure

instance (h : Tail f) : IsProbabilityMeasure h.law :=
  PMF.toMeasure.isProbabilityMeasure h.mass

lemma atom (n : ℕ) : h.law.real {n} = jump f n := by
  rw [measureReal_def,law,PMF.toMeasure_apply_singleton _ n (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (h.jump_nonneg n)

lemma nat_tail (n : ℕ) : f n = h.law.real (Set.Ici n) := by
  induction n with
  | zero =>
    have he : Set.Ici (0:ℕ) = Set.univ := by ext; simp
    rw [Nat.cast_zero,h.unit,he,probReal_univ]
  | succ n ih =>
    have he : Set.Ici n = {n} ∪ Set.Ici (n+1) := by
      ext i
      simp only [Set.mem_Ici,Set.mem_union,Set.mem_singleton_iff]
      omega
    have hd : Disjoint ({n} : Set ℕ) (Set.Ici (n+1)) := by simp
    rw [he,measureReal_union hd measurableSet_Ici,h.atom,jump] at ih
    change f ((n+1:ℕ):ℝ) = _
    linarith

lemma value (a : ℝ) : f a = h.law.real {n : ℕ | a ≤ (n:ℝ)} := by
  rw [h.rounded a,h.nat_tail]
  congr 1
  ext n
  exact Nat.ceil_le

end Tail
end Wall
end Mbl.Heisenberg
