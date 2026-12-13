module

public import Mbl.LateTime.Characters
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration along the circles of phases

Every differentiable translation with continuous derivative has
derivative of Haar average zero. This applies in particular to the
rotation of a single phase, with the rotation angle in radians.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus

namespace Mbl.LateTime

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
lemma swap_interval {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ → V}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x, ∫ t in (0:ℝ)..1, f x t ∂volume ∂μ) =
    ∫ t in (0:ℝ)..1, ∫ x, f x t ∂μ := by
  simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  apply integral_integral_swap
  have hh : IntegrableOn (Function.uncurry f) (Set.univ ×ˢ Set.Ioc (0:ℝ) 1)
      (μ.prod volume) := by
    apply (ContinuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
      hf.continuousOn).mono_set
    exact Set.prod_mono (Set.Subset.refl _) Set.Ioc_subset_Icc_self
  simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hh

variable {ι : Type*} [Fintype ι]

theorem translation_derivative (v : ℝ → UnitAddTorus ι) (hv : Continuous v)
    (ha : ∀ t u, v (t+u) = v t + v u)
    (F G : UnitAddTorus ι → V) (hf : Continuous F) (hg : Continuous G)
    (d : ∀ x, HasDerivAt (fun t : ℝ => F (x + v t)) (G x) 0) :
    ∫ x, G x ∂haar ι = 0 := by
  have hD (x : UnitAddTorus ι) (t : ℝ) :
      HasDerivAt (fun u => F (x + v u)) (G (x + v t)) t := by
    have hh := (d (x + v t)).scomp_of_eq t
      ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def, one_smul, add_assoc, ← ha, add_sub_cancel] using hh
  have eq (x : UnitAddTorus ι) :
      (∫ t in (0:ℝ)..1, G (x + v t)) = F (x + v 1) - F (x + v 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD x t)
      ((hg.comp (continuous_const.add hv)).intervalIntegrable _ _)
  have hint (t : ℝ) : Integrable (fun x => F (x + v t)) (haar ι) :=
    (hf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := swap_interval (μ := haar ι) (f := fun x t => G (x + v t))
    (hg.comp (continuous_fst.add (hv.comp continuous_snd)))
  simp_rw [eq, integral_sub (hint 1) (hint 0), integral_add_right_eq_self,
    sub_self, intervalIntegral.integral_const, sub_zero, one_smul] at hh
  exact hh.symm

theorem phase_integral_derivative [DecidableEq ι] (j : ι) (F G : UnitAddTorus ι → ℂ)
    (hf : Continuous F) (hg : Continuous G)
    (d : ∀ x, HasDerivAt
      (fun t : ℝ => F (x + Pi.single j ((t / (2 * Real.pi) : ℝ) : UnitAddCircle))) (G x) 0) :
    ∫ x, G x ∂haar ι = 0 := by
  refine translation_derivative
    (fun t => Pi.single j ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)) ?_ ?_ F G hf hg d
  · refine continuous_pi fun i => ?_
    by_cases hi : i = j
    · subst i
      simp only [Pi.single_eq_same]
      exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.div_const _)
    simp only [Pi.single_eq_of_ne hi]
    exact continuous_const
  · intro t u
    rw [add_div, AddCircle.coe_add, Pi.single_add]

end Mbl.LateTime
