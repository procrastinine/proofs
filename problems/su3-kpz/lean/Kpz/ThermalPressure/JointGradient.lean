import Kpz.ThermalPressure.JointCyclic
import Kpz.Profile.WaveStripCover
import Kpz.Profile.WaveStripPair

/-!
# The exact momentum factor and complex cut norm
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

theorem Model.gradient (A : Model E R ρ) (D : Transform ρ e)
    {b : cyclicSpace ρ e} {i : ι}
    (hg : e - R i e = (b : H) - E.T (-1) (b : H)) :
    ∀ᵐ x ∂cyclicLaw ρ e, 1 - A.row i x = (1 - A.space (-1) x) * D.transform b x := by
  let s := A.space (-1)
  let a : cyclicSpace ρ e := ⟨e,cyclicSpace_generator _ _⟩
  let c : cyclicSpace ρ e := ⟨ρ s b.val, cyclicSpace_invariant _ _ _ _ b.2⟩
  let g := orbit ρ e (A.row i)
  have h : a - g = b - c := by
    apply Subtype.ext
    change e - ρ (A.row i) e = b.val - ρ (A.space (-1)) b.val
    rw [A.action,A.shift]
    exact hg
  have hm : ∀ᵐ x ∂cyclicLaw ρ e, D.transform c x = s x * D.transform b x :=
    D.action (f := s) s.continuous.measurable .rfl b
  have hh := congrArg D.transform h
  rw [map_sub,map_sub] at hh
  filter_upwards [D.normalized, D.formula (A.row i), hm, Lp.coeFn_sub (D.transform a)
    (D.transform g), Lp.coeFn_sub (D.transform b) (D.transform c)] with x ha hg hc h₁ h₂
  change D.transform a x = 1 at ha
  change D.transform g x = A.row i x at hg
  change _ = D.transform a x - D.transform g x at h₁
  change _ = D.transform b x - D.transform c x at h₂
  rw [hh,h₂,ha,hg,hc,← one_sub_mul] at h₁
  exact h₁.symm

theorem complex_pair {b : ℝ → cyclicSpace ρ e} (D : Transform ρ e)
    (K : StripKernel (fun u v => ⟪b u,b v⟫_ℂ))
    (V : AnalyticVersion (fun u => D.transform (b u)) strip)
    {z w : ℂ} (hz : z ∈ strip) (hw : w ∈ strip) :
    K.K (conj z) w = ⟪V.value z,V.value w⟫_ℂ := by
  have he := (K.transpose (g := fun u v => ⟪b v,b u⟫_ℂ) (fun _ _ => rfl)).pair
    V.analytic V.analytic (fun u v => by
      rw [V.real u (strip_real _), V.real v (strip_real _),LinearIsometry.inner_map_map])
    w hw (conj z) (strip_conj hz)
  rw [starRingEnd_self_apply] at he
  exact he

end Joint

end Kpz.ThermalPressure
