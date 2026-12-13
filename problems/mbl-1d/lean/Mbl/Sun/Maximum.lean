module

public import Mbl.Sun.Envelope

/-!
# All times, all lengths and all allowed boundary conditions

Adding a spin can change the earlier Hamiltonian in a way that depends
on its orientation. We sum only the positive increases above the average
of the two earlier errors, with the same random fields in every branch.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Branches

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : ℕ → Type}
    (C : Branches ι τ) {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {ρ w v k : ℕ → ℝ}

variable [∀ n, Countable (τ n)] [∀ n, Nonempty (τ n)]

def maximumLoss (ω : Disorder) := ⨆ n, ⨆ t, C.loss n t ω

omit [∀ n, Countable (τ n)] in
theorem loss_le_maximum (n : ℕ) (t : τ n) (ω : Disorder) :
    C.loss n t ω ≤ C.maximumLoss ω := by
  have hb (j : ℕ) : (⨆ u, C.loss j u ω) ≤ 2 := ciSup_le fun u => (C.loss_mem j u ω).2
  have hu : BddAbove (Set.range fun u => C.loss n u ω) :=
    ⟨2, by rintro _ ⟨u, rfl⟩; exact (C.loss_mem n u ω).2⟩
  have hj : BddAbove (Set.range fun j => ⨆ u, C.loss j u ω) :=
    ⟨2, by rintro _ ⟨j, rfl⟩; exact hb j⟩
  exact (le_ciSup hu t).trans (le_ciSup hj n)

omit [∀ n, Countable (τ n)] in
theorem maximum_mem (ω : Disorder) : C.maximumLoss ω ∈ Set.Icc (0:ℝ) 2 :=
  let t := Classical.arbitrary (τ 0)
  ⟨(C.loss_mem 0 t ω).1.trans (C.loss_le_maximum 0 t ω),
   ciSup_le fun n => ciSup_le fun u => (C.loss_mem n u ω).2⟩

omit [∀ n, Nonempty (τ n)] in
theorem maximum_measurable : Measurable C.maximumLoss :=
  Measurable.iSup fun n => Measurable.iSup (C.loss_measurable n)

theorem maximum_integrable (μ : Measure Disorder) [IsFiniteMeasure μ] :
    Integrable C.maximumLoss μ :=
  Integrable.of_bound C.maximum_measurable.aestronglyMeasurable 2 <|
    Eventually.of_forall fun ω => (Real.norm_of_nonneg (C.maximum_mem ω).1).trans_le
      (C.maximum_mem ω).2

theorem memory_allowance {Y : ℕ → Disorder → ℝ}
    (h : C.Allowance w v Y) (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j)
    (hs : Summable v) (hi : ∀ j, Integrable (Y j) (Measure.infinitePi ν))
    {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hb : ∀ j, (∫ ω, Y j ω ∂Measure.infinitePi ν) ≤ p j)
    (ht : Summable p) :
    (∫ ω, C.maximumLoss ω ∂Measure.infinitePi ν) ≤ 2 * (∑' j, v j) * ∑' j, p j := by
  let μ := Measure.infinitePi ν
  let V := 2 * ∑' j, v j
  have hn : 0 ≤ V := mul_nonneg (by norm_num) (tsum_nonneg fun j => (hv j).le)
  let F := fun (n : ℕ) (ω : Disorder) => V * total (fun j => Y j ω) n
  have hF (n : ℕ) : Integrable (F n) μ :=
    (integrable_finsetSum _ (fun j _ => hi j)).const_mul V
  let G := fun n ω => min (C.maximumLoss ω) (F n ω)
  have hG (n : ℕ) : Integrable (G n) μ :=
    (C.maximum_integrable μ).inf (hF n)
  have hg (n : ℕ) (ω : Disorder) : 0 ≤ G n ω :=
    le_min (C.maximum_mem ω).1 (mul_nonneg hn
      (Finset.sum_nonneg fun j _ => h.nonneg j ω))
  have htend (ω : Disorder) : Tendsto (fun n => G n ω) atTop (nhds (C.maximumLoss ω)) := by
    have hm : Monotone (fun n => G n ω) := by
      apply monotone_nat_of_le_succ
      intro n
      apply min_le_min_left
      apply mul_le_mul_of_nonneg_left _ hn
      rw [total_add]
      exact le_add_of_nonneg_right (h.nonneg _ _)
    have hm' (n : ℕ) : G n ω ≤ C.maximumLoss ω := min_le_left _ _
    have hu : BddAbove (Set.range fun n => G n ω) :=
      ⟨_, by rintro _ ⟨n,rfl⟩; exact hm' n⟩
    have he : (⨆ n, G n ω) = C.maximumLoss ω := by
      refine le_antisymm (ciSup_le hm') (ciSup_le fun n => ciSup_le fun t => ?_)
      exact le_trans (le_min (C.loss_le_maximum n t ω)
        ((Allowance.bound C h hw hv hs n t ω).trans (min_le_right _ _))) (le_ciSup hu n)
    exact he ▸ tendsto_atTop_ciSup hm hu
  have ht' := tendsto_integral_of_dominated_convergence
    (μ := μ) (f := C.maximumLoss) (F := G) (fun _ => 2)
    (fun n => (hG n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω =>
      (Real.norm_of_nonneg (hg n ω)).trans_le
        ((min_le_left _ _).trans (C.maximum_mem ω).2)) (Eventually.of_forall htend)
  refine le_of_tendsto ht' (Eventually.of_forall fun n => ?_)
  refine (integral_mono (hG n) (hF n) (fun _ => min_le_right _ _)).trans ?_
  unfold F total
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun j _ => hb j)).trans
    (ht.sum_le_tsum _ (fun j _ => hp j))) hn

section Finite

variable [∀ n, Fintype (τ n)]

omit [∀ n, Countable (τ n)] in
/-- All lengths, all boundary conditions and all times in one estimate. -/
theorem simultaneous (h : C.Costs ν ρ w k) (hv : ∀ j, 0 < v j)
    (hs : Summable v) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ j, Fintype.card (τ j) * k j ≤ K * (v j)^2) :
    (∫ ω, (⨆ n, ⨆ t, ⨆ u, 1 - C.amplitude n t ω u) ∂Measure.infinitePi ν) ≤
      2 * K * (∑' j, v j)^2 := by
  have hi := C.row_cost h hv
  refine (C.memory_allowance (ν := ν) (C.row_allowance hv) h.positive hv hs
    (fun j => (hi j).1) (p := fun j => K * v j) (fun j => mul_nonneg hK (hv j).le)
    (fun j => (hi j).2.trans ?_) (hs.mul_left K)).trans_eq ?_
  · exact (div_le_iff₀ (hv j)).mpr (by rw [mul_assoc, ← sq]; exact hc j)
  · rw [tsum_mul_left]
    ring

omit [∀ n, Countable (τ n)] in
theorem simultaneous_moments {B : ℕ → ℝ} {N K : ℝ}
    (hN : (Fintype.card ι : ℝ) ≤ N) (hν : ∀ j, BoundedDensity (ν j) (ρ j))
    (hb : C.Moments ν B) (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j)
    (hv : ∀ j, 0 < v j) (hs : Summable v) (hK : 0 ≤ K)
    (hc : ∀ j, Fintype.card (τ j) * Path.rate N (ρ j) B w j ≤ K * (v j)^2) :
    (∫ ω, (⨆ n, ⨆ t, ⨆ u, 1 - C.amplitude n t ω u) ∂Measure.infinitePi ν) ≤
      2 * K * (∑' j, v j)^2 :=
  C.simultaneous (C.costs hN hν hb hw hl) hv hs hK hc

end Finite
end Mbl.Sun.Sequence.Branches
