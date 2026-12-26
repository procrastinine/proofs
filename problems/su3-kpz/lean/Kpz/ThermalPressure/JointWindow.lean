import Kpz.ThermalPressure.JointRates
import Kpz.ThermalPressure.JointRadius
import Kpz.ThermalPressure.RowWidth

/-!
# Recovering the full interval hypotheses from four cut estimates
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

open PhaseEnergy RowSum Jet.Strip
variable (A : Model E F.operators ρ) (D : Transform ρ e)
    {Y : RowIndex d → ℂ → H} {x h t : ℝ} {v : H}

open Scatter.Cell
variable {s : Set X} {k δ σ K L B T M r : ℝ}

/-- Simultaneous regularity, analytic energy and all real and paired
increment bounds over an arbitrary event in the momentum interval. -/
theorem window (he : ‖e‖ = 1) (hc : e ∈ E.core) (hY : F.Paired Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ (A : Model E F.operators ρ) (D : Transform ρ e)
      {s : Set X} {k δ σ K L h T M r : ℝ},
    Arc A s k δ σ → 1 ≤ M → 1/2 ≤ T → T < 1 → 1 ≤ r →
    1 ≤ σ^2*r^2 → 1 ≤ δ*σ^2*r^3 →
    let B := Continuation.apertureCost C p (3*M) T
    Cost E e δ σ B L h K → log B + 2 ≤ K → IncrementDecay F Y M r h K →
      Window ((cyclicLaw ρ e).restrict s) (fun i => (extend A D i).F)
        M r (rate δ σ K) T B := by
  obtain ⟨C,hc₀,p,hp⟩ := F.uniform (ρ:=ρ)
  refine ⟨C,hc₀,p,?_⟩
  intro A D s k δ σ K L h T M r I hm ht ht' hr hs hw B hC hK hF
  obtain ⟨ha,hb⟩ := I.outer he hc hC hK hr hs hw
  obtain ⟨h₁,h₂⟩ := hp A D (Measure.restrict_le_self (s:=s))
  have hreg (i) (hi : i ∈ rowSupport d M) :=
    h₂ T (3*M) ht' i (active_bound hm hi)
  refine ⟨by linarith,I.rate_nonneg hC.large,ha,hb,ht,h₁,hreg,?_,?_,?_,?_⟩
  · exact fun i hi x hx => bound_one I he hc hC hF D hi hx
  · exact fun i hi x hx => bound_adjacent I he hc hC hF D hi hx
  · exact fun i hi x hx => bound_slope I he hc hC hF D hi hx ht (hreg i hi) (h₁ i)
  intro i hi x hx t htl
  exact bound_pair I he hc hC hF D hY hi hx
    (by rw [abs_of_pos htl.1]; exact htl.2.trans_lt ht')

end RowFamily

end Joint

end Kpz.ThermalPressure
