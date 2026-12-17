import Kpz.ThermalPressure.JointRate

/-!
# Estimating a derivative by one binomially relaxing difference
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

open PhaseEnergy
variable {h L K U T : ℝ} {F : X → ℂ → ℂ}

include I in
theorem differential (D : Transform ρ e) (he : ‖e‖ = 1) (hc : e ∈ E.core)
    (hC : Cost E e δ σ B L h K) (ht : 1/2 ≤ T) (hU : 1 ≤ U)
    (ha : PhaseEnergy ((cyclicLaw ρ e).restrict s) F T B)
    (hr : RegularRow ((cyclicLaw ρ e).restrict s) F)
    (hv : v ∈ cyclicSpace ρ e) (hb : Decays E K U 1 v) {x : ℝ}
    (hy : ∀ᵐ y ∂cyclicLaw ρ e, ‖secant (F y) x h‖ = ‖A.delta y * coeff D v y‖) :
    SquareBound ((cyclicLaw ρ e).restrict s)
      (fun y => deriv (stripPhase (F y)) x) (rate δ σ K * U) := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability _ _ he
  let μ := (cyclicLaw ρ e).restrict s
  have hm : μ.real univ ≤ 8*δ*waveMass E e := by simpa [μ] using I.mass he hc
  have hi := ha.short_slope hr ht hC.trunc x
  refine ⟨mul_nonneg (I.rate_nonneg hC.large) (by linarith),
    Angle.measurable_derivative hr.lift.measurable hr.lift.analytic (strip_real _), hi.1,?_⟩
  rw [mul_pow,rate_square _ _ I.pos]
  have hp := I.pos
  have hk := hC.large
  by_cases hlo : σ^2 ≤ (K*U^2)⁻¹
  · obtain ⟨ht₀,ht₁⟩ := scale_pos hk hU
    have hs := secant_measurable ha.measurable x hC.step
    have hh := I.low D hv hs hy ht₀ ht₁ hlo hb
    refine (ha.secant_derivative hr ht hC.step hC.short (I.restricted D v hs hy).1 hh).trans ?_
    have hw : 4096*h^2*(B+4*μ.real univ) ≤ δ*σ^2 :=
      le_trans (by gcongr) hC.error
    rw [div_inv_eq_mul]
    have heq : δ*σ^2 ≤ δ*σ^2*K^2*U^2 := by
      exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU))
    change 8 * _ + 4096*h^2*(B+4*μ.real univ) ≤ _
    nlinarith [show 0 ≤ δ*σ^2*K^2*U^2 by positivity]
  refine hi.2.trans ?_
  have hv : 64*angleBudget μ B L ≤ δ*K := by
    refine le_trans ?_ hC.high
    unfold angleBudget
    have : 0 < L := lt_of_lt_of_le zero_lt_one hC.trunc
    gcongr
  apply hv.trans
  have hpos : 0 < K*U^2 := lt_of_lt_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hU))
  have hh := (inv_le_iff_one_le_mul₀ hpos).mp (not_le.mp hlo).le
  have hq := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ δ*K from mul_nonneg hp.le (by linarith))
  nlinarith [show 0 ≤ δ*σ^2*K^2*U^2 by positivity]

end Arc

end Joint

end Kpz.ThermalPressure
