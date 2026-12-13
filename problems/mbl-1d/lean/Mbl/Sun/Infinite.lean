module

public import Mbl.Sun.Run

/-!
# A uniform memory bound on the infinite product space

A single scalar random variable controls every volume and every real
time. Its expectation is bounded by a sum of coupling costs, which can
have a general summable profile.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)

/-- Maximal loss of memory at any real time over all finite systems. -/
def loss (ω : ℕ → ℝ) : ℝ := ⨆ n, C.lossThrough n ω

lemma lossThrough_bdd (ω : ℕ → ℝ) :
    BddAbove (Set.range fun n => C.lossThrough n ω) :=
  ⟨2, by rintro _ ⟨n,rfl⟩; exact (C.loss_bounded n ω).2⟩

theorem lossThrough_le (n : ℕ) (ω : ℕ → ℝ) : C.lossThrough n ω ≤ C.loss ω :=
  le_ciSup (C.lossThrough_bdd ω) n

theorem loss_mem (ω : ℕ → ℝ) : C.loss ω ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨(C.loss_bounded 0 ω).1.trans (C.lossThrough_le 0 ω),
    ciSup_le fun n => (C.loss_bounded n ω).2⟩

theorem deficit_le_loss_all (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    1 - C.amplitude n ω t ≤ C.loss ω :=
  (C.deficit_le_loss n ω t).trans (C.lossThrough_le n ω)

theorem loss_eq (ω : ℕ → ℝ) : C.loss ω = ⨆ n, ⨆ t, 1 - C.amplitude n ω t := by
  have hb : BddAbove (Set.range fun n => ⨆ t, 1 - C.amplitude n ω t) :=
    ⟨C.loss ω, by rintro _ ⟨n,rfl⟩; exact ciSup_le (C.deficit_le_loss_all n ω)⟩
  refine le_antisymm (ciSup_le fun n => ?_)
    (ciSup_le fun n => ciSup_le (C.deficit_le_loss_all n ω))
  induction n with
  | zero => exact le_ciSup hb 0
  | succ n ih => rw [C.loss_step]; exact max_le ih (le_ciSup hb (n+1))

theorem measurable_loss : Measurable C.loss := Measurable.iSup C.loss_measurable

theorem integrable_loss (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] :
    Integrable C.loss μ :=
  Integrable.of_bound C.measurable_loss.aestronglyMeasurable 2 <|
    Eventually.of_forall fun ω => (Real.norm_of_nonneg (C.loss_mem ω).1).trans_le (C.loss_mem ω).2

variable {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {N ρ : ℝ}

theorem memory_of_finite {L : ℝ}
    (h : ∀ n, (∫ x, (C.run n).peak x ∂law ν n) ≤ L) :
    (∫ ω, C.loss ω ∂Measure.infinitePi ν) ≤ L := by
  have ht := tendsto_integral_of_dominated_convergence
    (μ := Measure.infinitePi ν) (f := C.loss) (F := C.lossThrough) (fun _ => 2)
    (fun n => (C.loss_measurable n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω =>
      (Real.norm_of_nonneg (C.loss_bounded n ω).1).trans_le (C.loss_bounded n ω).2)
    (Eventually.of_forall fun ω => tendsto_atTop_ciSup (C.loss_mono ω) (C.lossThrough_bdd ω))
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  rw [C.loss_integral ν n]
  exact h n

/-- General form, with no assumption that the costs decay geometrically. -/
theorem memory_sum {B w v : ℕ → ℝ} {K : ℝ} (hN : (Fintype.card ι : ℝ) ≤ N)
    (hν : ∀ j, BoundedDensity (ν j) ρ) (hb : C.Moments ν B)
    (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j)
    (hv : ∀ j, 0 < v j) (hs : Summable v) (hK : 0 ≤ K)
    (hc : ∀ j, Path.rate N ρ B w j ≤ K * (v j)^2) :
    (∫ ω, C.loss ω ∂Measure.infinitePi ν) ≤ 2 * K * (∑' j, v j)^2 := by
  apply C.memory_of_finite
  intro n
  refine ((C.path hN hν hb n).memory_sum hw hl hv hc).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun j _ => (hv j).le)
    (hs.sum_le_tsum _ fun j _ => (hv j).le) 2) (by positivity)

/-- Below the square-root threshold, the expected supremum of the
losses over the entire sequence of finite systems decays exponentially
in the site b+1 of the tracked spin. -/
theorem infinite_memory {b : ℕ} {α G : ℝ} (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2)) :
    (∫ ω, C.loss ω ∂Measure.infinitePi ν) ≤
      8 * ρ * (Real.pi * G + 1) * (Real.sqrt 2 * α)^(b+1) /
        (1 - Real.sqrt (Real.sqrt 2 * α))^2 :=
  C.memory_of_finite fun n =>
    Path.quantum_sun_memory (hν 0).1 hG hα hcrit (C.path hN hν hb n)

end Mbl.Sun.Sequence.Chain
