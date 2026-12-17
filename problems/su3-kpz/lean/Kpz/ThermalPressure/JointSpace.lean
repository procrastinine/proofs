import Kpz.ThermalTransport.Equilibrium
import Kpz.Profile.WaveGelfand

/-!
# A simultaneous continuous model for the space, time and row actions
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

abbrev spatial (E : Equilibrium H) (m : ℤ) := (E.T m).toContinuousLinearMap

theorem spatial_adj (E : Equilibrium H) (m : ℤ) :
    star (spatial E m) = spatial E (-m) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simpa only [neg_neg] using! (E.inner_T (-m) v y).symm

theorem spatial_unitary (E : Equilibrium H) (m : ℤ) :
    spatial E m ∈ unitary (H →L[ℂ] H) := by
  constructor
  · rw [spatial_adj]
    exact ContinuousLinearMap.ext fun v =>
      (E.add _ _ v).trans (by rw [neg_add_cancel,E.zero]; rfl)
  rw [spatial_adj]
  exact ContinuousLinearMap.ext fun v =>
    (E.add _ _ v).trans (by rw [add_neg_cancel,E.zero]; rfl)

theorem time_unitary (E : Equilibrium H) (t : ℝ) :
    E.U t ∈ unitary (H →L[ℂ] H) := by
  constructor <;> rw [ContinuousLinearMap.star_eq_adjoint,E.group.adj,← E.group.add] <;>
    simp [E.group.zero]

/-- A faithful representation containing every row, translation and time evolution. -/
structure Model (E : Equilibrium H) (R : ι → H →L[ℂ] H)
    (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) where
  faithful : Function.Injective ρ
  space : ℤ → C(X,ℂ)
  time : ℝ → C(X,ℂ)
  row : ι → C(X,ℂ)
  shift : ∀ m, ρ (space m) = spatial E m
  evolution : ∀ t, ρ (time t) = E.U t
  action : ∀ i, ρ (row i) = R i
  unit : ∀ i, R i ∈ unitary (H →L[ℂ] H)

theorem model (E : Equilibrium H) (R : ι → H →L[ℂ] H)
    (hu : ∀ i, R i ∈ unitary (H →L[ℂ] H))
    (hr : ∀ i j, Commute (R i) (R j))
    (hs : ∀ i m, Commute (R i) (spatial E m))
    (ht : ∀ i t, Commute (R i) (E.U t)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)), Nonempty (Model E R ρ) := by
  let s := range (spatial E) ∪ range E.U ∪ range R
  have hunit (A) (h : A ∈ s) : A ∈ unitary (H →L[ℂ] H) := by
    rcases h with ((⟨m,rfl⟩|⟨t,rfl⟩)|⟨i,rfl⟩)
    · exact spatial_unitary E m
    · exact time_unitary E t
    · exact hu i
  have hcom (A) (ha : A ∈ s) (B) (hb : B ∈ s) : Commute A B := by
    rcases ha with ((⟨m,rfl⟩|⟨t,rfl⟩)|⟨i,rfl⟩) <;>
      rcases hb with ((⟨n,rfl⟩|⟨u,rfl⟩)|⟨j,rfl⟩)
    · exact ContinuousLinearMap.ext fun v =>
        (E.add _ _ v).trans (by rw [add_comm,← E.add]; rfl)
    · exact ContinuousLinearMap.ext (E.commute m u)
    · exact (hs j m).symm
    · exact (ContinuousLinearMap.ext (E.commute n t)).symm
    · exact (E.group.add t u).symm.trans (by rw [add_comm,E.group.add])
    · exact (ht j t).symm
    · exact hs i n
    · exact ht i u
    · exact hr i j
  obtain ⟨X,hX,hc,h₂,ρ,hi,hρ,-⟩ := exists_continuous_model (P := ⊤)
    hunit hcom (by simp) (by intro A _; exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
  choose f hf using fun m => hρ (show spatial E m ∈ s from .inl (.inl ⟨m,rfl⟩))
  choose g hg using fun t => hρ (show E.U t ∈ s from .inl (.inr ⟨t,rfl⟩))
  choose r hr using fun i => hρ (show R i ∈ s from .inr ⟨i,rfl⟩)
  exact ⟨X,hX,hc,h₂,ρ,⟨hi,f,g,r,hf,hg,hr,hu⟩⟩

end Joint

end Kpz.ThermalPressure
