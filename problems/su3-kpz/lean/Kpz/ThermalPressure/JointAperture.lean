import Kpz.ThermalPressure.JointEnergy
import Kpz.ThermalPressure.ProbeAxis

/-!
# Polynomial phase energy on any spectral submeasure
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

variable {r : ℝ → ι} {b : ℝ → cyclicSpace ρ e}
    {A : Model E R ρ} {D : Transform ρ e} {z : ℂ}

namespace Continuation
open Angle
variable (P : Continuation A D r b)
  (K : StripKernel (fun u v => ⟪b u,b v⟫_ℂ))

variable {ν : Measure X} {C s S T B : ℝ} {p : ℕ}

lemma on_submeasure (hν : ν ≤ cyclicLaw ρ e) (hz : z ∈ strip) :
    Integrable (fun x => Kpz.Profile.Cut.Angle.energy (P.F x z) (P.F x (conj z))) ν ∧
    ∫ x, Kpz.Profile.Cut.Angle.energy (P.F x z) (P.F x (conj z)) ∂ν ≤
      4 * (‖K.K (conj z) z‖ + ‖K.K z (conj z)‖) := by
  have h : ∀ᵐ x ∂cyclicLaw ρ e, ‖Kpz.Profile.Cut.Angle.energy (P.F x z) (P.F x (conj z))‖ ≤
      4 * (‖P.V.value z x‖^2 + ‖P.V.value (conj z) x‖^2) := by
    filter_upwards [P.energy_eq hz] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (P.energy_nonneg _ _),hx,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (A.delta_le x) 2
  have hi := ((P.sq_integrable z).add (P.sq_integrable (conj z))).const_mul 4
  have ht := hi.mono' (P.energy_measurable _).aestronglyMeasurable h
  refine ⟨ht.mono_measure hν, (integral_mono_measure hν
      (ae_of_all _ fun x => P.energy_nonneg x z) ht).trans ?_⟩
  rw [← P.sq_pair K hz, ← integral_const_mul]
  exact integral_mono_ae ht hi (h.mono fun _ hx => (le_abs_self _).trans hx)

def apertureCost (C : ℝ) (p : ℕ) (S T : ℝ) := 1 + 8*C*(2*S/(1-T))^p

theorem energy (hν : ν ≤ cyclicLaw ρ e)
    (hc : 0 ≤ C) (hs : 0 ≤ s) (hS : s ≤ S) (ht : T < 1)
    (hb : ∀ z ∈ strip, ‖K.K (conj z) z‖ ≤ C*(s/(1-2*|z.im|))^p) :
    PhaseEnergy ν P.F T (apertureCost C p S T) := by
  have hsn := hs.trans hS
  have htn : 0 < 1-T := by linarith
  refine ⟨ht,le_add_of_nonneg_right (by positivity),P.phase,P.measurable,?_⟩
  have bound (w : ℂ) (hw : |w.im| ≤ (1+T)/4) :
      ‖K.K (conj w) w‖ ≤ C*(2*S/(1-T))^p := by
    have he : 0 < 1-2*|w.im| := by linarith
    refine (hb w (by unfold strip; simp only [mem_ofPred_eq]; linarith)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hc)
    rw [div_le_div_iff₀ he htn]
    nlinarith [mul_le_mul_of_nonneg_left hw hsn,mul_le_mul_of_nonneg_right hS htn.le]
  intro z hz
  obtain ⟨hi,he⟩ := P.on_submeasure K hν
    (z := z) (by unfold strip; simp only [mem_ofPred_eq]; linarith)
  have hd := bound (conj z) (by simpa using hz)
  rw [starRingEnd_self_apply] at hd
  exact ⟨hi, he.trans (by unfold apertureCost; linarith [bound z hz])⟩

theorem regular (hν : ν ≤ cyclicLaw ρ e) (hc : 0 ≤ C) (hs : 0 ≤ s)
    (hb : ∀ z ∈ strip, ‖K.K (conj z) z‖ ≤ C*(s/(1-2*|z.im|))^p) :
    RegularRow ν P.F :=
  fun _ ht => ⟨_,P.energy K hν hc hs le_rfl ht.2 hb⟩

end Continuation

end Joint

end Kpz.ThermalPressure
