import Kpz.ThermalPressure.JointRows
import Kpz.ThermalPressure.JointPairTest
import Kpz.Profile.WaveCyclicFull

/-!
# Rectangular rows and the joint action of a conjugate pair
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

open Kpz.ThermalState.Fusion
variable {d : ℕ} {i : RowIndex d} {z : ℂ}
  {F : RowFamily E e d} {A : Model E F.operators ρ} {D : Transform ρ e}

namespace RowFamily

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma cut_mem (A : Model E F.operators ρ) (i : RowIndex d) (u : ℝ) :
    F.b i u ∈ cyclicSpace ρ e :=
  A.cut_mem (i := (i,u)) (F.gradient i u)

def cut (A : Model E F.operators ρ) (i : RowIndex d) (u : ℝ) : cyclicSpace ρ e :=
  ⟨F.b i u,cut_mem A i u⟩

def extend (A : Model E F.operators ρ) (D : Transform ρ e) (i : RowIndex d) :
    Continuation A D (fun u => (i,u)) (cut A i) :=
  Classical.choice (A.continuation D (fun u => F.gradient i u) (F.K i))

theorem Paired.identify (A : Model E F.operators ρ) (D : Transform ρ e)
    {Y : RowIndex d → ℂ → H} (h : F.Paired Y) (he : ‖e‖ = 1)
    (i : RowIndex d) (hz : z ∈ strip) :
    Y i z ∈ cyclicSpace ρ e ∧
      ∀ᵐ p ∂cyclicLaw ρ e, coeff D (Y i z) p = (extend A D i).pair z p := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability ρ e he
  let P := extend A D i
  have hi : MemLp (P.pair z) 2 (cyclicLaw ρ e) :=
    MemLp.of_bound (P.pair_measurable z).aestronglyMeasurable 1
      (ae_of_all _ fun p => (P.pair_unit hz p).le)
  obtain ⟨V,hV⟩ := D.surjective (hi.toLp _)
  have hy : ∀ᵐ p ∂cyclicLaw ρ e, D.transform V p = P.pair z p := by
    rw [hV]
    exact hi.coeFn_toLp
  obtain ⟨S,hs,h₀,hk⟩ := h
  obtain ⟨K₀⟩ := (hk i e h₀).1
  have hh : EqOn (fun x => ⟪x,Y i z⟫_ℂ) (fun x => ⟪x,V.val⟫_ℂ) S := by
    intro x hx
    obtain ⟨⟨K₁⟩,kt⟩ := hk i x hx
    obtain ⟨K,hK⟩ := kt z hz
    exact hK.symm.trans (P.pair_test hz hy K₀ K₁ K)
  have h' : Y i z = V.val := ext_inner_left ℂ fun x =>
    hh.closure (by fun_prop) (by fun_prop) (hs x)
  rw [h', coeff_mem D V.2]
  exact ⟨V.2,hy⟩

end RowFamily

end Joint

end Kpz.ThermalPressure
