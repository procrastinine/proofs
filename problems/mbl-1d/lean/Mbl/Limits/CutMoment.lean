module

public import Mbl.Limits.CutSearch

/-!
# Exponential moments of random cut distances

The uniform search budget has an exponential tail with rate one. A
cover by overlapping strips gives integrability at every smaller
nonnegative exponent.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

namespace CutScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ u : ℝ} {l₀ : ℕ} {s : ℕ → ℕ → Set Ω}

/-- Integrability follows from the tail bound alone. The random
variable need not have a density or even be nonnegative. -/
theorem integrable_exp {Y : Ω → ℝ} {K a : ℝ} (hY : Measurable Y) (_hK : 0 < K)
    (ht : ∀ u : ℝ, 1 ≤ u → P.real {ω | u < Y ω} ≤ K * Real.exp (-u))
    (ha : 0 ≤ a) (ha1 : a < 1) :
    Integrable (fun ω => Real.exp (a * Y ω)) P := by
  let f := fun ω => Real.exp (a * Y ω)
  let S (n : ℕ) := {ω | (n : ℝ) + 1 < Y ω ∧ Y ω ≤ (n : ℝ) + 3}
  have hm : Measurable f := Real.continuous_exp.measurable.comp (measurable_const.mul hY)
  have hv (x : ℝ) : IntegrableOn f {ω | Y ω ≤ x} P := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) hm.aestronglyMeasurable
      (Real.exp (a*x)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_le hY measurable_const)] with ω hω
    exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ha))
  have hi (n : ℕ) : IntegrableOn f (S n) P :=
    (hv (n+3)).mono_set (fun _ h => h.2)
  have hc (n : ℕ) : (∫ ω in S n, ‖f ω‖ ∂P) ≤
      (K * Real.exp (3*a-1)) * Real.exp (a-1)^n := by
    have hs : MeasurableSet (S n) := (measurableSet_lt measurable_const hY).inter
      (measurableSet_le hY measurable_const)
    have h₁ : (∫ ω in S n, ‖f ω‖ ∂P) ≤ ∫ _ in S n, Real.exp (a*(n+3)) ∂P := by
      refine integral_mono_ae (hi n).norm (integrable_const _) ?_
      filter_upwards [ae_restrict_mem hs] with ω hω
      exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2 ha))
    rw [setIntegral_const, smul_eq_mul] at h₁
    have h₂ : P.real (S n) ≤ K * Real.exp (-((n : ℝ)+1)) :=
      (measureReal_mono (show S n ⊆ {ω | (n : ℝ)+1 < Y ω} from fun _ h => h.1)).trans
        (ht _ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc K, ← Real.exp_add]
    congr 2
    ring
  have hg := (summable_geometric_of_lt_one (Real.exp_pos (a-1)).le
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (K * Real.exp (3*a-1))
  have hu := integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hc hg)
  refine integrableOn_univ.mp (((hv 2).union hu).mono_set ?_)
  intro ω _
  by_cases hω : Y ω ≤ 2
  · exact Or.inl hω
  · refine Or.inr (Set.mem_iUnion.mpr ⟨⌊Y ω-2⌋₊,?_,?_⟩)
    · linarith [Nat.floor_le (show 0 ≤ Y ω-2 by linarith)]
    · linarith [Nat.lt_floor_add_one (Y ω-2)]

end CutScale

end Mbl.Limits
