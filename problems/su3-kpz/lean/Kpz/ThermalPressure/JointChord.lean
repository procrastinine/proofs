import Kpz.ThermalPressure.JointDifferences

/-!
# The centered paired increment from a single spatial primitive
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

lemma chord_norm (f : ℂ → ℂ) (hf : PhasePath f) (x t : ℝ) :
    ‖conjugatePair f t x - 1‖ = ‖f x * f x - f (edge x (-t/2)) * f (edge x (t/2))‖ := by
  have hs : f x * conj (f x) = 1 := by
    simpa only [Complex.conj_ofReal] using hf.reflection x (strip_real _)
  rw [conjugatePair,norm_sub_rev,←one_mul ‖1 - _‖,
    ← show ‖(f x)^2‖ = 1 by rw [norm_pow,real_unit hf,one_pow],
    ← norm_mul,mul_sub,mul_one,←mul_assoc,←mul_pow,hs,one_pow,one_mul,sq]

theorem Paired.coeff_chord (hY : F.Paired Y) (he : ‖e‖ = 1) (ht : |t| < 1)
    (hv : Y i x - Y i (edge x (-t/2)) = v - E.T (-1) v) :
    v ∈ cyclicSpace ρ e ∧ ∀ᵐ y ∂cyclicLaw ρ e,
      ‖conjugatePair ((extend A D i).F y) t x - 1‖ =
        ‖A.delta y * coeff D v y‖ := by
  obtain ⟨h₁,hx⟩ := hY.identify A D he i (strip_real x)
  obtain ⟨h₂,hz⟩ := hY.identify A D he i (lower (x:=x) ht)
  refine ⟨A.primitive_mem (by rw [← hv]; exact (cyclicSpace ρ e).sub_mem h₁ h₂),?_⟩
  have hh := congrArg (coeff D) hv
  rw [map_sub,map_sub] at hh
  have hm := coeff_mul D v (A.space (-1))
  rw [A.shift] at hm
  have hc : conj (edge x (-t/2)) = edge x (t/2) := by
    apply Complex.ext <;> simp [neg_div]
  filter_upwards [hx,hz,hm,
    Lp.coeFn_sub (coeff D (Y i x)) (coeff D (Y i (edge x (-t/2)))),
    Lp.coeFn_sub (coeff D v) (coeff D (E.T (-1) v))] with y ha hb hm h₃ h₄
  change coeff D (E.T (-1) v) y = A.space (-1) y * coeff D v y at hm
  rw [hh,h₄,Pi.sub_apply,Pi.sub_apply,ha,hb,hm,←one_sub_mul,
    Continuation.pair,Continuation.pair,Complex.conj_ofReal,hc] at h₃
  rw [chord_norm _ ((extend A D i).phase y),← h₃]
  rfl

end RowFamily

end Joint

end Kpz.ThermalPressure
