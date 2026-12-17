import Kpz.ThermalPressure.JointRate

/-!
# Choosing a polynomial outer rapidity radius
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
lemma outer (he : ‖e‖ = 1) (hc : e ∈ E.core) (hC : Cost E e δ σ B L h K)
    (hK : log B + 2 ≤ K) {r : ℝ}
    (hr : 1 ≤ r) (hs : 1 ≤ σ^2*r^2) (hw : 1 ≤ δ*σ^2*r^3) :
    4 * ((cyclicLaw ρ e).restrict s).real Set.univ ≤ (rate δ σ K*r)^2 ∧
      2 * PhaseEnergy.slope ((cyclicLaw ρ e).restrict s) B ≤ (rate δ σ K)^2*r^3 := by
  let μ := (cyclicLaw ρ e).restrict s
  have hd := I.pos
  have hk := hC.large
  have ht := hC.static
  have hh : μ.real Set.univ ≤ 8*δ*waveMass E e := by simpa [μ] using I.mass he hc
  have hm : μ.real Set.univ ≤ 4*δ*K := by
    nlinarith [mul_le_mul_of_nonneg_left ht hd.le]
  have hc₀ : δ*K^2 ≤ δ*σ^2*K^2*r^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ δ*K^2 by positivity)]
  have hc₁ : δ*K^2 ≤ δ*σ^2*K^2*r^3 := hc₀.trans
    (by rw [show r^3 = r^2*r by ring,← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hr)
  have hc₂ : 1 ≤ δ*σ^2*K^2*r^3 := by
    calc
      _ ≤ (δ*σ^2*r^3)*K^2 := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ hk)
      _ = _ := by ring
  rw [mul_pow,rate_square _ _ hd]
  constructor
  · change 4*μ.real Set.univ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hk (n:=2)) hd.le,
      mul_le_mul_of_nonneg_left hk (show 0 ≤ δ*K by positivity)]
  · have hu := mul_le_mul hK hm (measureReal_nonneg (μ := μ)) (by linarith : 0 ≤ K)
    change 2*(8*((log B+2)*μ.real Set.univ+2)) ≤ _
    nlinarith

end Arc

end Joint

end Kpz.ThermalPressure
