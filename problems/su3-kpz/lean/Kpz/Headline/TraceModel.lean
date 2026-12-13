import Kpz.Headline.TraceMeasured

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n m : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}


open Angular.RankOne
variable [NeZero (d-1)]

theorem model_of_law {D : Cut Ω} {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}
    (hd : 2 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hm₂ : trace (normalizedProbe q * normalizedProbe q) = d)
    (hν₀ : SFinite D.ν) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hm : ∀ i z, Measurable (fun y => F y i z))
    (hi : Isometry D F (normalizedProbe q)) (hg : Gram D F (d/2))
    (hs : Source D (fun y => F y 0) (normalizedProbe q))
    (ha : Scalable D (fun y => F y 0)) (hc : UnitCost D) :
    ∃ E : Cut Ω, E.ν = D.ν ∧ E.p 0 = D.p 0 ∧ Model E F q := by
  obtain ⟨E,hν,hp,hE,hS',hR⟩ := hs.extend
  refine ⟨E,hν,hp,hd,hh,ht,hq,hm₂,?_,hE,hu,hm,?_,?_,hS',hR,?_,?_⟩
  · rwa [hν]
  · unfold Isometry
    rw [hν]
    exact hi
  · unfold Gram annulus
    rw [hν,hp]
    exact hg
  · unfold Scalable
    rw [hν,hp]
    exact ha
  · unfold UnitCost
    rw [hν,hp]
    exact hc

lemma reflected_model {D : Cut Ω} {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}
    (hd : 2 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hm₂ : trace (normalizedProbe q * normalizedProbe q) = d)
    (hν₀ : SFinite D.ν) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hm : ∀ i z, Measurable (fun y => F y i z))
    (hi : Isometry D F (normalizedProbe q)) (hg : Gram D F (d/2))
    (ho : Origin D (fun y => F y 0) d) (hp : Measurable (D.p 0))
    (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0)
    (ha : Scalable D (fun y => F y 0)) (hc : UnitCost D) :
    ∃ E : Cut (Bool × Ω), E.ν = (Reflection.cut D).ν ∧ E.p 0 = (Reflection.cut D).p 0 ∧
      Model E (Reflection.stack F) q := by
  have hν : SFinite (Reflection.cut D).ν := by
    change SFinite (Reflection.law D.ν)
    infer_instance
  have hf : (fun y => Reflection.stack F y 0) = Reflection.field (fun y => F y 0) := rfl
  refine model_of_law hd hh ht hq hm₂ hν (Reflection.stack_unit hu)
    (Reflection.stack_measurable hm) (Reflection.isometry hi hu) (Reflection.gram hg hp)
    ?_ ?_ (Reflection.unit_cost hc)
  · have hi' := Reflection.isometry hi hu
    refine ⟨hi'.regular (Reflection.stack_unit hu) (Reflection.stack_measurable hm) hd,
      hi'.classical (Reflection.stack_unit hu),?_,?_,Reflection.signed_measurable hp,
      Reflection.zero hz⟩
    · rw [hf]
      exact Reflection.symmetric _ _
    · rw [hf]
      exact Reflection.origin ho
  · rw [hf]
    exact Reflection.scalable ha

variable [IsMarkovKernel κ]

def State.initial {J₀ : JointRows hS q Q κ} (C : State J₀) : Cut (RowSpace d) :=
  ⟨C.ν,fun _ y => -Views.momentum y,0⟩

theorem State.model_with_charge (hd : 2 ≤ d) (j : Fin n)
    {J₀ : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ} (C : State J₀) :
    ∃ D : Cut (PhysicalSpace d), D.ν = (Reflection.cut C.initial).ν ∧
      D.p 0 = (Reflection.cut C.initial).p 0 ∧ Model D (Reflection.stack field) (S.V.T j) := by
  let D₀ := C.initial
  have h₀ : State.Based C D₀ := ⟨rfl,rfl⟩
  have hq := (Optical.basis_charge S j).2
  have hh := S.V.herm j
  have ht := S.V.trace_T j
  have hf : SFinite D₀.ν := by
    rw [h₀.measure]
    infer_instance
  exact reflected_model hd hh ht hq (probe_trace J₀) hf field_unit field_measurable
    (h₀.isometry hh ht hq) (h₀.gram hh ht hq) (State.Based.origin hd j h₀) h₀.measurable
    h₀.nonzero (h₀.scalable hd) h₀.unit_cost

theorem State.model (hd : 2 ≤ d) (j : Fin n)
    {J₀ : JointRows hS (S.V.T j) (normalizedProbe (S.V.T j)) κ} (C : State J₀) :
    ∃ D : Cut (PhysicalSpace d), Model D (Reflection.stack field) (S.V.T j) := by
  obtain ⟨D,_,_,hD⟩ := C.model_with_charge hd j
  exact ⟨D,hD⟩

/-- The spatial marginal of a model is kept together with the physical
joint spectrum from which it was obtained. This condition is unchanged
when the time coordinate of a cut is specified. -/
def Realized (D : Cut (PhysicalSpace d)) (q : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (S : Setting (d^2-1) d) (hS : IsDefiningSU S) (_ : S.h = swapM)
    (κ : Kernel ℝ Kpz.Profile.Cut.PhaseCoordinates) (_ : IsMarkovKernel κ)
    (J : JointRows hS q (normalizedProbe q) κ) (_ : J.Physical) (C : State J),
    D.ν = (Reflection.cut C.initial).ν ∧ D.p 0 = (Reflection.cut C.initial).p 0

theorem model_exists (hd : 2 ≤ d) :
    ∃ (D : Cut (PhysicalSpace d)) (q : Matrix (Fin d) (Fin d) ℂ),
      Model D (Reflection.stack field) q ∧ Realized D q := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  let j : Fin (d^2-1) := ⟨0,by have := Nat.pow_le_pow_left hd 2; omega⟩
  obtain ⟨κ,hκ,J,hJ⟩ := Kpz.Profile.Cut.exists_physical hS hP (S.V.herm j)
    (Optical.basis_charge S j).2 (S.V.trace_T j)
  obtain ⟨C⟩ := state_exists J
  obtain ⟨D,hν,hp,hD⟩ := C.model_with_charge hd j
  exact ⟨D,S.V.T j,hD,S,hS,hP,κ,hκ,J,hJ,C,hν,hp⟩

end Kpz.Headline.Static
