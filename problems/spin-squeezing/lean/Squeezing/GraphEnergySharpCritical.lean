module

public import Squeezing.GraphEnergySharpWindowCap
public import Squeezing.GraphEnergyVolume

@[expose] public section

/-!
# Critical bounds on measured spin and charge

Write the planar volume explicitly in the pressure before taking
expectations. The same term cancels in both moment estimates.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Gaussian (step step_le step_normal step_pos step_sq)
open GraphDynamics
variable {N : ℕ} {P : Mat N} {A : Single}
  {J Jz β m c u v r a b t w q z δ η D κ τ s e C K : ℝ}

theorem qz_positive {σ : Op N} (d : Density σ) : 0 ≤ mean σ ((jz N)^2) := by
  have hz : (jz N).toLinearMap.IsSymmetric := by
    rw [←PathQuench.transverse_z]
    exact transverse_symmetric 0 1
  have hh := cov_self_nonneg d hz
  rw [cov] at hh
  rw [sq]
  linarith only [hh,sq_nonneg (mean σ (jz N))]

theorem casimir_mean {σ : Op N} (d : Density σ) :
    mean σ (jx N)^2 ≤ mean σ (casimir N) := by
  have hx : (jx N).toLinearMap.IsSymmetric := jx_symmetric
  have hy : (transverse N 1 0).toLinearMap.IsSymmetric := transverse_symmetric 1 0
  have hu := cov_self_nonneg d hx
  have hv := cov_self_nonneg d hy
  rw [cov] at hu hv
  rw [casimir,mean_add,mean_add,sq (jx N),sq (transverse N 1 0)]
  linarith only [hu,hv,qz_positive d,sq_nonneg (mean σ (transverse N 1 0))]

theorem critical_pressure (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hK : frob P ≤ K) (hC : 0 ≤ C) (hN : (C+2)*step N ≤ 1)
    (ha : 0 ≤ β*J/2) (hv : 0 ≤ β*Jz/2) (hx : β*J/2 ≤ 2 + C*step N)
    (hy : β*Jz/2+2*τ ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ProductEnergy.logZ (xxz 0 J Jz P) β +
      step N * ((N:ℝ)⁻¹ * mean (base (xxz 0 J Jz P) β) (casimir N)) +
      τ * ((N:ℝ)⁻¹ * mean (base (xxz 0 J Jz P) β) ((jz N)^2)) ≤
      N*Real.log 2 + Real.log (Volume.width N (β*J/2)) + windowPrice C K c τ := by
  have hz : |(0:ℝ)| ≤ width 2 c := by
    rw [abs_zero]
    exact (width_pos (by norm_num) hc).le
  have hh := critical_cap h hg hn hc hK hC hN ha hv hx hy ht ht'
    (Or.inl rfl : X=X ∨ X=Y) hz hz
  rw [Complex.ofReal_zero,zero_scale_op,zero_scale_op,add_zero,add_zero] at hh
  have hp := hh _ (gibbs_density (ferro_symm J Jz P) β)
  rw [mean_add,mean_add,mean_scale,mean_scale,mean_scale,mean_scale] at hp
  rw [pressure_id,Volume.width]
  unfold step at hp ⊢
  linarith only [hp]

theorem critical_limits (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hK : frob P ≤ K) (hC : 0 ≤ C) (hN : (C+2)*step N ≤ 1)
    (ha : 0 ≤ β*J/2) (hv : 0 ≤ β*Jz/2) (hx : β*J/2 ≤ 2 + C*step N)
    (hy : β*Jz/2+2*τ ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hl : N*Real.log 2 + Real.log (Volume.width N (β*J/2)) - D ≤
      ProductEnergy.logZ (xxz 0 J Jz P) β) :
    ProductEnergy.logZ (xxz 0 J Jz P) β ≤
        N*Real.log 2 + Real.log (Volume.width N (β*J/2)) + windowPrice C K c τ ∧
      mean (base (xxz 0 J Jz P) β) (casimir N) / (N:ℝ)^2 ≤
        (D+windowPrice C K c τ)*step N ∧
      mean (base (xxz 0 J Jz P) β) ((jz N)^2) / (N:ℝ) ≤
        (D+windowPrice C K c τ)/τ := by
  have hh := critical_pressure h hg hn hc hK hC hN ha hv hx hy ht ht'
  have d := gibbs_density (ferro_symm J Jz P) β
  have hq := qz_positive d
  have hs := step_pos hn
  have hm := (sq_nonneg _).trans (casimir_mean d)
  have h₁ := mul_nonneg hs.le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hm)
  have h₂ := mul_nonneg ht.le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) hq)
  refine ⟨by linarith only [h₁,h₂,hh],?_,?_⟩
  · have h₃ : step N * ((N:ℝ)⁻¹ * mean (base (xxz 0 J Jz P) β) (casimir N)) ≤
        D+windowPrice C K c τ := by linarith only [hl,h₂,hh]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₃ hs.le)
    rw [mul_comm (step N),mul_assoc _ (step N),←sq,step_sq]
    ring
  rw [le_div_iff₀ ht,div_eq_inv_mul]
  linarith only [hl,h₁,hh]

end Squeezing.GraphEnergy.Sharp
