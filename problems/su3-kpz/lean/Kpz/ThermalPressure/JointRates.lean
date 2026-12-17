import Kpz.ThermalPressure.JointIncrements
import Kpz.ThermalPressure.PhaseProbe

/-!
# The differential and paired bounds on the same interval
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

variable {A D}
  (I : Arc A s k δ σ) (he : ‖e‖ = 1) (hc : e ∈ E.core)
  (hC : Cost E e δ σ B L h K)
  (hF : IncrementDecay F Y M r h K)

include I he hc hC hF

theorem bound_slope (D : Transform ρ e) (hi : i ∈ rowSupport d M)
    (hx : width i + |x| ≤ r) (ht : 1/2 ≤ T)
    (ha : PhaseEnergy ((cyclicLaw ρ e).restrict s) (extend A D i).F T B)
    (hr : RegularRow ((cyclicLaw ρ e).restrict s) (extend A D i).F) :
    SquareBound ((cyclicLaw ρ e).restrict s)
      (fun y => deriv (stripPhase ((extend A D i).F y)) x)
      (rate δ σ K * (width i + |x|)^2 / width i) := by
  have hv : derivativeCut F i x h ∈ cyclicSpace ρ e :=
    (cyclicSpace ρ e).smul_mem _ ((cyclicSpace ρ e).sub_mem (cut_mem A _ _) (cut_mem A _ _))
  have hb := I.differential D he hc hC ht (scale_large i x) ha hr hv
    (hF.difference i hi x hx) ((coeff_secant A D i x hC.step).mono fun _ hh => congrArg norm hh)
  apply hb.mono
  rw [le_div_iff₀ (width_pos i),mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [scale_large i x]))
    (I.rate_nonneg hC.large)

theorem bound_pair (D : Transform ρ e) (hY : F.Paired Y)
    (hi : i ∈ rowSupport d M) (hx : width i + |x| ≤ r) (ht : |t| < 1) :
    ∫ y in s, ‖conjugatePair ((extend A D i).F y) t x - 1‖^2 ∂cyclicLaw ρ e ≤
      (rate δ σ K * (width i+|x|))^2 := by
  obtain ⟨v,hv,hb⟩ := hF.paired i hi x hx t ht
  obtain ⟨hc₁,hc₂⟩ := hY.coeff_chord A D he ht hv
  have hm : Measurable (fun y => conjugatePair ((extend A D i).F y) t x - 1) :=
    ((pair_measurable (extend A D i).measurable t).comp
      (measurable_const.prodMk measurable_id)).sub measurable_const
  have hu y : ‖conjugatePair ((extend A D i).F y) t x - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [paired_unit ((extend A D i).phase y) _ ht,norm_one]; norm_num)
  have hh := I.projected D he hc hC.large hC.static (scale_large i x)
    le_rfl hc₁ hb hm hu hc₂
  rw [mul_one] at hh
  exact hh.budget

end RowFamily

end Joint

end Kpz.ThermalPressure
