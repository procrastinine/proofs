module

public import Quench.Protocol.MarkIntegrals

/-!
# Exact ordered expansion from the Volterra equation

With all future marks fixed, insert one earlier point by the
integral equation. The resulting telescoping identity is exact at
every order. Absolute summability of the unfinished integrals
removes the last term. This step uses no uniform moment estimate.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped Classical

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Density H} {P U : ℝ → H →ₗ[ℂ] H} {n : ℕ} {R : ℝ} {c : Profile κ}

def variation (ρ : Density H) (P U : ℝ → H →ₗ[ℂ] H) (A : H →ₗ[ℂ] H) (t s : ℝ) :=
  LinearMap.trace ℂ H (A * (ρ.heat (↑(t-s) : ℂ) * P s) * U s)

def Volterra (ρ : Density H) (P U : ℝ → H →ₗ[ℂ] H) (b : ℝ) :=
  ∀ (A : H →ₗ[ℂ] H) (t : ℝ), t ∈ Icc 0 b →
    IntegrableOn (variation ρ P U A t) (Ioo 0 t) ∧
    LinearMap.trace ℂ H (A * U t) - LinearMap.trace ℂ H (A * ρ.heat t) =
      ∫ s in Ioo 0 t, variation ρ P U A t s

theorem Volterra.residual_step (h : Volterra ρ P U 1) (x : Angles n) :
    residual ρ P U n x - residual ρ P (fun t => ρ.heat t) n x =
      ∫ s : ℝ, residual ρ P U (n+1) (Fin.cons s x) := by
  by_cases ho : Ordered x
  · have he : (fun s : ℝ => residual ρ P U (n+1) (Fin.cons s x)) =
        (Ioo 0 (firstTime x)).indicator (variation ρ P U (future ρ P x) (firstTime x)) := by
      funext s
      have ht : firstTime (Fin.cons s x) = s := by simp [firstTime]
      by_cases hs : s ∈ Ioo 0 (firstTime x)
      · simp only [residual,ordered_cons,ho,true_and,ite_eq_left hs,ht,
          future_cons,variation,indicator_of_mem hs]
      simp only [residual,ordered_cons,ho,true_and,ite_eq_right hs,indicator_of_notMem hs]
    rw [he,integral_indicator measurableSet_Ioo]
    simp only [residual,ite_eq_left ho]
    exact (h _ _ (Ioc_subset_Icc_self ho.firstTime_mem)).2
  simp [residual,ordered_cons,ho]

theorem integral_residual_empty (ρ : Density H) (P U : ℝ → H →ₗ[ℂ] H) :
    (∫ x, residual ρ P U 0 x) = LinearMap.trace ℂ H (U 1) := by
  have hz : volume (univ : Set (Angles 0)) = 1 :=
    Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
  have ho (x : Angles 0) : Ordered x :=
    ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  simp [residual,ho,firstTime,future,marked,chronology_empty,measureReal_def,hz]

variable [FiniteDimensional ℂ H] [Fintype κ] {X : κ → H →ₗ[ℂ] H}

theorem Volterra.telescope (h : Volterra ρ (sourceMap X c) U 1) (hρ : ρ.Faithful)
    (hc : BoundedField c R) (hu : PathContinuous U) (n : ℕ) :
    orderTerm (records ρ X) (insertions c) n =
      (∫ x, residual ρ (sourceMap X c) U n x) -
      (∫ y, residual ρ (sourceMap X c) U (n+1) y) := by
  rw [← hc.free_order X hρ,integral_cons (hc.residual_integrable X hρ hu _),
    eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← integral_sub (hc.residual_integrable X hρ hu _)
      (hc.residual_integrable X hρ (heat_path ρ) _)]
  exact integral_congr_ae (.of_forall fun x => (h.residual_step x).symm)

theorem Volterra.expansion (h : Volterra ρ (sourceMap X c) U 1) (hρ : ρ.Faithful)
    (hc : BoundedField c R) (hu : PathContinuous U) :
    HasSum (orderTerm (records ρ X) (insertions c)) (LinearMap.trace ℂ H (U 1)) := by
  have hs : Summable (orderTerm (records ρ X) (insertions c)) := by
    simpa only [hc.free_order X hρ] using hc.residual_summable X hρ (heat_path ρ)
  rw [hs.hasSum_iff_tendsto_nat]
  simp only [h.telescope hρ hc hu,Finset.sum_range_sub',integral_residual_empty]
  simpa only [sub_zero] using
    (hc.residual_summable X hρ hu).tendsto_atTop_zero.const_sub (LinearMap.trace ℂ H (U 1))

theorem Volterra.partition (h : Volterra ρ (sourceMap X c) U 1) (hρ : ρ.Faithful)
    (hc : BoundedField c R) (hu : PathContinuous U) :
    Quench.Protocol.partition (records ρ X) c = LinearMap.trace ℂ H (U 1) :=
  (h.expansion hρ hc hu).tsum_eq

end Quench.Protocol
end
