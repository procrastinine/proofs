import Kpz.ThermalPressure.JointArc
import Kpz.ThermalPressure.ProbeSquare

/-!
# From binomial moments to increments on an arbitrary spectral event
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

open Kpz.Setting
variable {A : Model E R ρ} {D : Transform ρ e}
  {δ σ C B k : ℝ} {s : Set X} {N : ℕ}

namespace Arc
variable (I : Arc A s k δ σ)
    {a : ℝ} {v : H} {Y : X → ℂ}

include I in
lemma restricted (D : Transform ρ e) (v : H) (hm : Measurable Y)
    (hy : ∀ᵐ x ∂cyclicLaw ρ e, ‖Y x‖ = ‖A.delta x * coeff D v x‖) :
    Integrable (fun x => ‖Y x‖^2) ((cyclicLaw ρ e).restrict s) ∧
    ∫ x in s, ‖Y x‖^2 ∂cyclicLaw ρ e ≤ σ^2 * (∫ x in s, ‖coeff D v x‖^2 ∂cyclicLaw ρ e) := by
  have hh : ∀ᵐ x ∂(cyclicLaw ρ e).restrict s,
      ‖‖Y x‖^2‖ ≤ σ^2 * ‖coeff D v x‖^2 := by
    filter_upwards [ae_restrict_mem I.measurable,ae_restrict_of_ae hy] with x hx hv
    rw [Real.norm_of_nonneg (sq_nonneg _),hv,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (I.radius x hx) _) (sq_nonneg _)
  have ht := ((coeff_integrable D v).restrict (s := s)).const_mul (σ^2)
  have hi := ht.mono' (hm.norm.pow_const _).aestronglyMeasurable hh
  rw [← integral_const_mul]
  exact ⟨hi,integral_mono_ae hi ht (hh.mono fun _ h => (le_abs_self _).trans h)⟩

include I in
theorem low (D : Transform ρ e) (hv : v ∈ cyclicSpace ρ e)
    (hm : Measurable Y) (hy : ∀ᵐ x ∂cyclicLaw ρ e, ‖Y x‖ = ‖A.delta x * coeff D v x‖)
    (ha : 0 < a) (ha' : a ≤ 1) (hk : σ^2 ≤ a)
    (hb : ∀ n : ℕ, ‖⟪v,(meanShift E ^ n) v⟫_ℂ‖ ≤ B/(1+a)^n) :
    ∫ x in s, ‖Y x‖^2 ∂cyclicLaw ρ e ≤ σ^2 * (16*δ*B/a) := by
  have hl := (pow_le_pow_left₀ (norm_nonneg _) I.center 2).trans hk
  exact (I.restricted D v hm hy).2.trans (mul_le_mul_of_nonneg_left
    (A.abel D hv ha ha' hb (norm_ph _ _) hl I.pos I.small I.measurable I.cover) (sq_nonneg _))

include I in
theorem increment (D : Transform ρ e) (he : ‖e‖ = 1) (hc : e ∈ E.core)
    (hv : v ∈ cyclicSpace ρ e) (hm : Measurable Y) (hu : ∀ x, ‖Y x‖ ≤ 2)
    (hy : ∀ᵐ x ∂cyclicLaw ρ e, ‖Y x‖ = ‖A.delta x * coeff D v x‖)
    (ha : 0 < a) (ha' : a ≤ 1) (hC : 2*waveMass E e ≤ B)
    (hb : ∀ n : ℕ, ‖⟪v,(meanShift E ^ n) v⟫_ℂ‖ ≤ B/(1+a)^n)
    (hB : 0 ≤ C) (hct : σ^2 * (16*δ*B/a) ≤ C^2) :
    SquareBound ((cyclicLaw ρ e).restrict s) Y C := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability _ _ he
  have hi := (I.restricted D v hm hy).1
  refine ⟨hB,hm,hi,le_trans ?_ hct⟩
  by_cases hk : σ^2 ≤ a
  · exact I.low D hv hm hy ha ha' hk hb
  have hh : ∀ᵐ x ∂(cyclicLaw ρ e).restrict s, ‖Y x‖^2 ≤ (4:ℝ) :=
    ae_of_all _ fun x => by nlinarith [norm_nonneg (Y x),hu x]
  refine (integral_mono_ae hi (integrable_const _) hh).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  have hp := I.pos
  have hq : 0 ≤ B := (mul_nonneg (by norm_num) (waveMass_nonneg _ _)).trans hC
  calc
    _ ≤ 16*δ*B := by nlinarith [I.mass he hc,mul_le_mul_of_nonneg_left hC hp.le]
    _ ≤ _ := by rw [← mul_div_assoc,le_div_iff₀ ha,mul_comm (16*δ*B)]
                exact mul_le_mul_of_nonneg_right (not_le.mp hk).le (by positivity)

end Arc

end Joint

end Kpz.ThermalPressure
