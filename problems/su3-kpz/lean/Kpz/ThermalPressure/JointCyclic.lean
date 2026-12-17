import Kpz.ThermalPressure.JointSpace
import Kpz.Profile.WaveGenerator
import Kpz.Profile.WaveCyclicAction

/-!
# The charge generates all real cut vectors
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- Spatial mixing recovers the primitive of any charge gradient in
the same cyclic subspace. -/
theorem Model.primitive_mem (A : Model E R ρ) {b : H}
    (hδ : b - E.T (-1) b ∈ cyclicSpace ρ e) : b ∈ cyclicSpace ρ e := by
  have hn (n : ℕ) : E.T n b - b ∈ cyclicSpace ρ e := by
    induction n with
    | zero => simp [E.zero]
    | succ n ih =>
      have ht := cyclicSpace_invariant ρ e (A.space (n+1)) _ hδ
      rw [A.shift] at ht
      change E.T ((n:ℤ)+1) (b - E.T (-1) b) ∈ _ at ht
      rw [map_sub, E.add,add_neg_cancel_right] at ht
      simpa using (cyclicSpace ρ e).add_mem ht ih
  let : CompleteSpace (cyclicSpace ρ e) := (cyclicSpace_closed _ _).completeSpace_coe
  rw [← (cyclicSpace ρ e).orthogonal_orthogonal]
  refine (Submodule.mem_orthogonal _ b).mpr fun u hu => ?_
  apply tendsto_nhds_unique _ (E.cluster u b)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  exact (sub_eq_zero.mp (by rw [← inner_sub_right]; exact
    (Submodule.mem_orthogonal' _ u).mp hu _ (hn n) : ⟪u,E.T n b⟫_ℂ - ⟪u,b⟫_ℂ = 0)).symm

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem Model.cut_mem (A : Model E R ρ) {b : H} {i : ι}
    (hg : e - R i e = b - E.T (-1) b) : b ∈ cyclicSpace ρ e := by
  apply A.primitive_mem
  rw [← hg,← A.action]
  exact (cyclicSpace ρ e).sub_mem (cyclicSpace_generator _ _)
    (cyclicSpace_invariant _ _ _ _ (cyclicSpace_generator _ _))

abbrev Transform (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) :=
  CyclicSpectrum ρ e (cyclicLaw ρ e) id

theorem transform_exists (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) {e : H} (he : ‖e‖ = 1) :
    Nonempty (Transform ρ e) := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability _ _ he
  exact cyclicSpectrum_exists (MeasurePreserving.id _) fun f =>
    ⟨f, f.continuous.measurable, .rfl⟩

theorem Model.frequency (A : Model E R ρ) (D : Transform ρ e) (he : e ∈ E.core) :
    ∃ ω : X → ℝ, Measurable ω ∧ ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e,
      Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x := by
  have h₀ : A.time 0 = 1 := A.faithful (by rw [A.evolution,E.group.zero,map_one])
  have hadd (s t) : A.time (s+t) = A.time s * A.time t := by
    apply A.faithful
    rw [map_mul,A.evolution,A.evolution,A.evolution,E.group.add]
  have hu (t) (x : X) : ‖A.time t x‖ = 1 :=
    unitary_value ρ A.faithful (by rw [A.evolution]; exact time_unitary _ _) x
  obtain ⟨w,-,hw⟩ := E.generator _ he
  apply D.frequency _ h₀ hadd hu (w := E.U 0 w)
  simp_rw [A.evolution]
  exact hw 0

end Joint

end Kpz.ThermalPressure
