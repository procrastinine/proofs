import Kpz.ThermalPressure.JointFamily
import Kpz.ThermalPressure.JointDifferential
import Kpz.ThermalPressure.RowWindow

/-!
# Spectral coefficients of single, consecutive and secant changes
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

lemma coeff_cut (i : RowIndex d) (x : ℝ) :
    ∀ᵐ y ∂cyclicLaw ρ e, 1 - (extend A D i).F y x =
      A.delta y * coeff D (F.b i x) y := by
  filter_upwards [(extend A D i).real x,
    A.gradient D (b := cut A i x) (i := (i,x)) (F.gradient i x)] with y hy hg
  rw [hy,coeff_mem D (cut_mem A i x)]
  exact hg

lemma coeff_change (i j : RowIndex d) (x u : ℝ) :
    ∀ᵐ y ∂cyclicLaw ρ e, (extend A D j).F y u - (extend A D i).F y x =
      A.delta y * coeff D (F.b i x - F.b j u) y := by
  rw [map_sub]
  filter_upwards [coeff_cut A D i x,coeff_cut A D j u,
      Lp.coeFn_sub (coeff D (F.b i x)) (coeff D (F.b j u))] with y hi hj h
  rw [h,Pi.sub_apply,mul_sub,←hi,←hj]
  ring

def derivativeCut (F : RowFamily E e d) (i : RowIndex d) (x h : ℝ) :=
  (h:ℂ)⁻¹ • (F.b i x - F.b i (x+h))

lemma coeff_secant (i : RowIndex d) (x : ℝ) (hp : 0 < h) :
    ∀ᵐ y ∂cyclicLaw ρ e, secant ((extend A D i).F y) x h =
      A.delta y * coeff D (derivativeCut F i x h) y := by
  rw [derivativeCut,map_smul]
  filter_upwards [coeff_change A D i i x (x+h),
    Lp.coeFn_smul (h:ℂ)⁻¹ (coeff D (F.b i x - F.b i (x+h)))] with y hy he
  rw [he,Pi.smul_apply,smul_eq_mul,secant_value _ _ hp,hy,div_eq_mul_inv]
  ring

end RowFamily

end Joint

end Kpz.ThermalPressure
