module

public import Squeezing.GibbsSymmetry

@[expose] public section

/-!
# Continuous changes of the temperature and of the couplings

Finite-temperature expectation values vary continuously even when the
spectrum has crossings. Positivity of the thermal partition function follows
directly from a spectral resolution of the computational trace.
-/

noncomputable section
namespace Squeezing.GibbsContinuity
open ChainOperators HybridGibbs Conjecture

variable {N : ℕ}

theorem partition_ne (H : Op N) (hH : H.toLinearMap.IsSymmetric) (β : ℝ) :
    basisTrace (NormedSpace.exp ((-β:ℂ) • H)) ≠ 0 := by
  have hp := gibbs_lower_bound H 1 hH β 1 (fun v hv => by
    simp [GuardHilbert.expval,hv])
  intro hz
  norm_num [gibbs,hz] at hp

theorem trace_continuous (N : ℕ) : Continuous (basisTrace (N:=N)) := by
  unfold basisTrace
  apply continuous_finsetSum
  intro x _
  let f := ContinuousLinearMap.apply ℂ (Space N) (EuclideanSpace.single x (1:ℂ))
  exact (EuclideanSpace.proj x).continuous.comp f.continuous

theorem exponential_continuous (N : ℕ) :
    Continuous (NormedSpace.exp : Op N → Op N) := by
  rw [← continuousOn_univ, ←Metric.eball_top_eq_univ (0 : Op N),
    ←NormedSpace.expSeries_radius_eq_top ℂ (Op N)]
  exact NormedSpace.continuousOn_exp

theorem thermal {α : Type*} [TopologicalSpace α] {H A : α → Op N} {β : α → ℝ}
    (hH : Continuous H) (hA : Continuous A) (hb : Continuous β)
    (hs : ∀ x, (H x).toLinearMap.IsSymmetric) :
    Continuous (fun x => gibbs (H x) (A x) (β x)) := by
  have hw : Continuous (fun x => NormedSpace.exp ((-(β x):ℂ) • H x)) :=
    (exponential_continuous N).comp ((Complex.continuous_ofReal.comp hb).neg.smul hH)
  exact Complex.continuous_re.comp (((trace_continuous N).comp (hw.mul hA)).div
    ((trace_continuous N).comp hw) (fun x => partition_ne _ (hs x) _))

theorem energy (H : Op N) (hH : H.toLinearMap.IsSymmetric) :
    Continuous (gibbs H H) :=
  thermal continuous_const continuous_const continuous_id (fun _ => hH)

end Squeezing.GibbsContinuity
