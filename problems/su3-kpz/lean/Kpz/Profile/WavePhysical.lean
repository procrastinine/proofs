import Kpz.Profile.WavePhysicalIsometry
import Kpz.Profile.WavePhysicalSpace

/-!
# The physical joint representation for all rectangular rows

The normalized charge, translations, physical evolution and rectangular
rows have a single spectral representation. The realization is defined
on a countable sequence of complex coordinates over each momentum,
with the correct conditional frequency measure and jointly measurable
unit multipliers at all real rapidities.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


set_option maxHeartbeats 800000 in
theorem exists_physical (hS : IsDefiningSU S) (hP : S.h = swapM)
    (hh : q.IsHermitian) (hq : q ≠ 0) (ht : trace q = 0) :
    ∃ (κ : Kernel ℝ PhaseCoordinates) (_ : IsMarkovKernel κ)
      (J : JointRows hS q (normalizedProbe q) κ), J.Physical := by
  obtain ⟨X,hX,hc,h₂,ρ,hi,hr,hI⟩ := exists_continuous_model
    (physical_unitary hS) (physical_commute hS hP) isClosed_H0 (physical_centered hS)
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace (Hs d) := tracial_separable d
  let : IsProbabilityMeasure (cyclicLaw ρ (ev q)) :=
    cyclicLaw_probability _ _ (normalized_charge hh hq ht)
  obtain ⟨f,hf⟩ := hr (show ShL 1 ∈ physicalOperators S hS from .inl rfl)
  have hu (x) : ‖f x‖ = 1 :=
    unitary_value ρ hi (by rw [hf]; exact shift_unitary _) x
  obtain ⟨a,ha⟩ := dense_coordinates ρ (ev q)
  obtain ⟨κ,hκ,⟨D⟩⟩ := ha.disintegrate (shift_law hh hq ht hu hf)
  obtain ⟨hn,hH,hT⟩ := normalize_probe hh ht
  obtain ⟨A,hfull,hA⟩ := charge_spectrum D ht hn hI hf hu (fun _ => rfl)
  choose V hV using fun t : ℝ => hr
    (show U t ∈ physicalOperators S hS from .inr (.inl ⟨t,rfl⟩))
  obtain ⟨ω,hω,hE⟩ := charge_frequency D ht hi V hV
  have he (t : ℝ) : Diagonal A (U t)
      (fun p => Complex.exp ((t:ℂ) * ω p * Complex.I)) := by
    rw [← hV t]
    exact hA (V t) _ (by fun_prop) (hE t)
  choose g hg using fun r : RowIndex d × ℝ => hr
    (show rectangularRows S hS r.1 r.2 ∈ physicalOperators S hS from
      .inr (.inr ⟨r.1,r.2,rfl⟩))
  have hm : StronglyMeasurable (fun r => ρ (g r) (ev q)) := by
    simp_rw [hg]
    exact rectangular_measurable hS _
  have hb (r : RowIndex d × ℝ) (x : X) : ‖g r x‖ = 1 :=
    unitary_value ρ hi (by rw [hg]; exact rectangular_unitary hS _ _) x
  obtain ⟨F,hF,hU,hfF⟩ := ha.unit_family g hm hb (fun x => (f x).arg)
  have hd (r : RowIndex d × ℝ) : Diagonal A (rectangularRows S hS r.1 r.2)
      (fun p => F (p,r)) := by
    rw [← hg r]
    exact hA (g r) _ (hF.comp (measurable_id.prodMk measurable_const)) (hfF r)
  have hR (r : RowIndex d × ℝ) :
      InvariantSpace A.space (ContinuousLinearMap.adjoint (rectangularRows S hS r.1 r.2)) := by
    rw [← hg r,← ContinuousLinearMap.star_eq_adjoint,← map_star]
    have hfc : (fun p => conj (F (p,r))) ∘
        (fun x => ((f x).arg,evaluations a x)) =ᵐ[cyclicLaw ρ (ev q)] (star (g r) : C(X,ℂ)) := by
      filter_upwards [hfF r] with x hx
      rw [Function.comp_apply,hx,ContinuousMap.star_apply,Complex.star_def]
    exact (hA _ _ (Complex.continuous_conj.measurable.comp
      (hF.comp (measurable_id.prodMk measurable_const))) hfc).stable
  exact ⟨κ,hκ,⟨hn,hH,hT,A,ω,hω,time_marginal ht hn hω he,
    fun p i u => F (p,i,u),hF,fun _ _ _ => hU _,fun i u => hd (i,u),
    fun i u => hR (i,u)⟩,⟨he,hfull⟩⟩

end Kpz.Profile.Cut
