module

public import Mbl.Sun.AvalancheChain
public import Mbl.Sun.AvalancheMajorant

/-!
# A common bound for all observations of the exterior

The loss is the supremum over all finite extensions, all real times
and every Boolean function of the exterior spins. It bounds the chance
that any recorded bit changes. Choosing an energy resolution for the
proof leaves this observable unchanged.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix MeasureTheory Mbl.Memory Avalanche Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)

def testLoss (k n : ℕ) (f : States Unit n → Bool) (ω : ℕ → ℝ) :=
  worst ((C.run n).H (take n ω)) (test (f ∘ exterior k n))

def wordLoss (k : ℕ) (ω : ℕ → ℝ) := ⨆ n, ⨆ f, C.testLoss k n f ω

lemma testLoss_mem (k n : ℕ) (f : States Unit n → Bool) (ω : ℕ → ℝ) :
    C.testLoss k n f ω ∈ Set.Icc (0:ℝ) 2 :=
  worst_mem ((C.run n).herm _) (test_hermitian _) (test_square _)

lemma testLoss_le (k n : ℕ) (f : States Unit n → Bool) (ω : ℕ → ℝ) :
    C.testLoss k n f ω ≤ C.wordLoss k ω := by
  have hb (n : ℕ) : (⨆ f, C.testLoss k n f ω) ≤ 2 :=
    ciSup_le fun f => (C.testLoss_mem k n f ω).2
  have hu : BddAbove (Set.range fun n => ⨆ f, C.testLoss k n f ω) :=
    ⟨2, by rintro _ ⟨n,rfl⟩; exact hb n⟩
  exact (le_ciSup (Set.finite_range (fun f => C.testLoss k n f ω)).bddAbove f).trans
    (le_ciSup hu n)

lemma wordLoss_mem (k : ℕ) (ω : ℕ → ℝ) :
    C.wordLoss k ω ∈ Set.Icc (0:ℝ) 2 :=
  ⟨(C.testLoss_mem k 0 (fun _ => false) ω).1.trans (C.testLoss_le _ _ _ _),
    ciSup_le fun n => ciSup_le fun f => (C.testLoss_mem k n f ω).2⟩

lemma wordLoss_measurable (k : ℕ) : Measurable (C.wordLoss k) := by
  refine Measurable.iSup fun n => Measurable.iSup fun f => ?_
  exact (worst_measurable (C.run n).measurable (C.run n).herm
    (test_hermitian (f ∘ exterior k n)) (test_square _)).comp (take_measurable n)

lemma wordLoss_integrable (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (C.wordLoss k) μ :=
  Integrable.of_bound (C.wordLoss_measurable k).aestronglyMeasurable 2
    (Eventually.of_forall fun ω => (Real.norm_of_nonneg (C.wordLoss_mem k ω).1).trans_le
      (C.wordLoss_mem k ω).2)

/-- This applies to the entire word as well as to any finite-valued
record computed from the word, even one chosen after the sample. -/
theorem recordChange_le {κ : Type*} [Fintype κ] [DecidableEq κ] (k n : ℕ)
    (f : States Unit n → κ) (ω : ℕ → ℝ) (t : ℝ) :
    changed ((C.run n).H (take n ω)) (f ∘ exterior k n) t ≤ C.wordLoss k ω := by
  apply changed_le ((C.run n).herm _)
  intro b
  exact (deficit_le_worst ((C.run n).herm _) (test_hermitian _) (test_square _) t).trans
    (C.testLoss_le k n (b ∘ f) ω)

theorem wordChange_le (k n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    C.wordChange k n ω t ≤ C.wordLoss k ω :=
  C.recordChange_le k n id ω t

variable {w : ℕ → ℝ}

theorem wordLoss_le_majorant (hw : ∀ j, 0 < w j) (k : ℕ) (ω : ℕ → ℝ) :
    C.wordLoss k ω ≤ majorant (C.wordIncrement w) k ω := by
  refine ciSup_le fun n => ciSup_le fun f =>
    (le_min (C.testLoss_mem k n f ω).2 ?_).trans (partialLoss_le _ k n ω)
  have hp := C.exterior_distance hw k n ω f
  have hh := (C.run n).herm (take n ω)
  exact (worst_le_distance hh (test_hermitian _) (test_square _) (hw n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (distance_nonneg hh _ (hw n)) hp 2)
      (by norm_num))

end Mbl.Sun.Sequence.Chain
