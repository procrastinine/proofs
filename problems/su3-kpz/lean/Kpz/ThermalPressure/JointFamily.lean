import Kpz.ThermalPressure.JointAperture
import Kpz.ThermalPressure.JointNormalize
import Kpz.ThermalPressure.JointPaired

/-!
# The regularity and simultaneous energy cost of the rectangular family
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

theorem uniform (F : RowFamily E e d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ (A : Model E F.operators ρ) (D : Transform ρ e)
      {ν : Measure X}, ν ≤ cyclicLaw ρ e →
      (∀ i, RegularRow ν (extend A D i).F) ∧
      ∀ T S : ℝ, T < 1 → ∀ i, width i ≤ S →
        PhaseEnergy ν (extend A D i).F T (Continuation.apertureCost C p S T) := by
  obtain ⟨C,hc,p,hp⟩ := F.bound
  refine ⟨C,hc,p,fun A D _ hν => ⟨fun i => ?_,fun T S ht i hi => ?_⟩⟩
  · exact (extend A D i).regular (F.K i) hν hc (width_pos i).le (hp i)
  · exact (extend A D i).energy (F.K i) hν hc (width_pos i).le hi ht (hp i)

theorem normalized (F : RowFamily E e d) (he : e ≠ 0) :
    ∃ a : ℂ, ‖a • e‖ = 1 ∧
      (∀ i u, (F.scale a).R i u = F.R i u) ∧
      (∀ i u, (F.scale a).b i u = a • F.b i u) ∧
      ∀ Y, F.Paired Y → (F.scale a).Paired (fun i z => a • Y i z) := by
  refine ⟨(‖e‖:ℂ)⁻¹,?_,fun _ _ => rfl,fun _ _ => rfl,fun _ h => h.scale _⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

end RowFamily

end Joint

end Kpz.ThermalPressure
