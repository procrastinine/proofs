import Kpz.ThermalPressure.JointLocal
import Kpz.ThermalPressure.JointDerivative
import Kpz.Profile.WaveAbelDecay

/-!
# A common rate for all four types of cut correlations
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

open PhaseEnergy
variable {v : H} {h L K U P : ℝ}

/-- Relative size `P` and squared relaxation scale `K U²`. -/
def Decays (E : Equilibrium H) (K U P : ℝ) (v : H) : Prop :=
  ∀ n : ℕ, ‖⟪v,(meanShift E ^ n) v⟫_ℂ‖ ≤ K*P^2/(1+(K*U^2)⁻¹)^n

/-- Conditions used when probing one interval of momenta. -/
structure Cost (E : Equilibrium H) (e : H) (δ σ B L h K : ℝ) : Prop where
  step : 0 < h
  short : h ≤ 1/8
  trunc : 1 ≤ L
  large : 1 ≤ K
  static : 2 * waveMass E e ≤ K
  high : 64 * (2*(log L)^2*(8*δ*waveMass E e) +
    (8/L)*(2*(8*δ*waveMass E e)+B)) ≤ δ*K
  error : 4096*h^2*(B+4*(8*δ*waveMass E e)) ≤ δ*σ^2

def rate (δ σ K : ℝ) := 16 * Real.sqrt δ * σ * K

lemma rate_square (K σ : ℝ) (hd : 0 < δ) : rate δ σ K ^ 2 = 256 * δ * σ^2 * K^2 := by
  rw [rate,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hd.le];ring

lemma scale_pos (hK : 1 ≤ K) (hU : 1 ≤ U) :
    0 < (K*U^2)⁻¹ ∧ (K*U^2)⁻¹ ≤ 1 := by
  have h : 1 ≤ K*U^2 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hU)
  exact ⟨inv_pos.mpr (one_pos.trans_le h),inv_le_one_of_one_le₀ h⟩

namespace Arc

variable (I : Arc A s k δ σ)

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
include I in
lemma nonneg : 0 ≤ σ := (norm_nonneg _).trans I.center

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
include I in
lemma rate_nonneg (hK : 1 ≤ K) : 0 ≤ rate δ σ K :=
  mul_nonneg (mul_nonneg (by positivity) I.nonneg) (by linarith)

include I in
theorem projected (D : Transform ρ e) (he : ‖e‖ = 1) (hc : e ∈ E.core)
    (hK : 1 ≤ K) (hw : 2*waveMass E e ≤ K) (hU : 1 ≤ U) (hP : 1 ≤ P)
    (hv : v ∈ cyclicSpace ρ e) (hb : Decays E K U P v)
    {Y : X → ℂ} (hm : Measurable Y) (hu : ∀ x, ‖Y x‖ ≤ 2)
    (hy : ∀ᵐ x ∂cyclicLaw ρ e, ‖Y x‖ = ‖A.delta x * coeff D v x‖) :
    SquareBound ((cyclicLaw ρ e).restrict s) Y (rate δ σ K * P * U) := by
  obtain ⟨ha,ha'⟩ := scale_pos hK hU
  refine I.increment D he hc hv hm hu hy ha ha'
    (hw.trans (le_mul_of_one_le_right (by linarith : 0 ≤ K) (one_le_pow₀ hP))) hb
    (mul_nonneg (mul_nonneg (I.rate_nonneg hK) (by linarith)) (by linarith)) ?_
  rw [div_inv_eq_mul,mul_pow,mul_pow,rate_square _ _ I.pos]
  have hp := I.pos
  nlinarith [show 0 ≤ δ*σ^2*K^2*P^2*U^2 by positivity]

end Arc

end Joint

end Kpz.ThermalPressure
