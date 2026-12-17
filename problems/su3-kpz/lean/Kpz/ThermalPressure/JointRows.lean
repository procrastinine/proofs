import Kpz.ThermalPressure.JointSpace
import Kpz.ThermalState.Fusion
import Kpz.Profile.WaveStripKernel

/-!
# Physical data for simultaneous rectangular thermal rows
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

open Kpz.ThermalState.Fusion
variable {d : ℕ}

/-- A rectangular family on the equilibrium Hilbert space.
The vectors `b` are spatial primitives of the changes in `e`. -/
structure RowFamily (E : Equilibrium H) (e : H) (d : ℕ) where
  R : RowIndex d → ℝ → H →L[ℂ] H
  b : RowIndex d → ℝ → H
  unit : ∀ i u, R i u ∈ unitary (H →L[ℂ] H)
  rows : ∀ i u j v, Commute (R i u) (R j v)
  spatial : ∀ i u m, Commute (R i u) (Joint.spatial E m)
  time : ∀ i u t, Commute (R i u) (E.U t)
  gradient : ∀ i u, e - R i u e = b i u - E.T (-1) (b i u)
  K : ∀ i, StripKernel (fun u v => ⟪b i u,b i v⟫_ℂ)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ i, ∀ z ∈ strip,
    ‖(K i).K (conj z) z‖ ≤ C*(width i/(1-2*|z.im|))^p

namespace RowFamily

variable (F : RowFamily E e d)

/-- At conjugate rapidities a double row can be identified by testing on
a dense set of local observables containing the charge. -/
def Paired (Y : RowIndex d → ℂ → H) : Prop :=
  ∃ S : Set H, Dense S ∧ e ∈ S ∧ ∀ i, ∀ x ∈ S,
    Nonempty (StripKernel (fun u v => ⟪(F.R i u).adjoint x,(F.R i v).adjoint x⟫_ℂ)) ∧
    ∀ z ∈ strip, ∃ K : StripKernel (fun u v => ⟪x,F.R i v (F.R i u e)⟫_ℂ),
      K.K z (conj z) = ⟪x,Y i z⟫_ℂ

def operators (a : RowIndex d × ℝ) := F.R a.1 a.2

theorem realize :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)), Nonempty (Model E F.operators ρ) :=
  model E _ (fun a => F.unit a.1 a.2)
    (fun a b => F.rows a.1 a.2 b.1 b.2)
    (fun a m => F.spatial a.1 a.2 m)
    (fun a t => F.time a.1 a.2 t)

end RowFamily

end Joint

end Kpz.ThermalPressure
