module

public import Squeezing.GraphEnergyGaussianBalancePacketIntensity

@[expose] public section

/-!
# Positive ladder edges and endpoints

On either side of the central charge every sector reaching the more
distant endpoint also reaches the nearer one. Precisely these sectors
have nonzero raising coefficient on the intervening edge.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}


theorem site_inside : |site N j| ≤ spin N l ↔ l ≤ j ∧ j+l ≤ N := by
  rw [site,spin,abs_le]
  constructor
  · intro h
    constructor
    · exact_mod_cast (by linarith only [h.1] : (l:ℝ) ≤ j)
    exact_mod_cast (by linarith only [h.2] : (j:ℝ)+l ≤ N)
  rintro ⟨h₁,h₂⟩
  have h₃ : (l:ℝ) ≤ j := by exact_mod_cast h₁
  have h₄ : (j:ℝ)+l ≤ N := by exact_mod_cast h₂
  constructor <;> linarith only [h₃,h₄]

theorem inside_down (hj : N/2 ≤ j) (h : |site N (j+1)| ≤ spin N l) :
    |site N j| ≤ spin N l := by
  rw [site_inside] at h ⊢
  omega

theorem inside_up (hj : j < N/2) (h : |site N j| ≤ spin N l) :
    |site N (j+1)| ≤ spin N l := by
  rw [site_inside] at h ⊢
  omega

theorem edge_pos (hn : 0 < N) (h : |site N j| ≤ spin N l)
    (h' : |site N (j+1)| ≤ spin N l) : 0 < edge N j l := by
  rw [abs_le] at h
  rw [site_next,abs_le] at h'
  rw [edge,GraphSpin.value]
  apply div_pos _ (by positivity)
  apply Real.sqrt_pos.mpr
  rw [show spin N l*(spin N l+1)-site N j*(site N j+1) =
    (spin N l-site N j)*(spin N l+site N j+1) by ring]
  exact mul_pos (by linarith only [h'.2]) (by linarith only [h.1])

theorem edge_sq (h : |site N j| ≤ spin N l ∨ |site N (j+1)| ≤ spin N l) :
    edge N j l ^2 = upper N j l := by
  have hh : 0 ≤ GraphSpin.value N l-site N j*(site N j+1) := by
    rw [GraphSpin.value,show spin N l*(spin N l+1)-site N j*(site N j+1) =
      (spin N l-site N j)*(spin N l+site N j+1) by ring]
    rcases h with h|h
    · rw [abs_le] at h
      exact mul_nonneg (by linarith only [h.2]) (by linarith only [h.1])
    rw [site_next,abs_le] at h
    exact mul_nonneg (by linarith only [h.2]) (by linarith only [h.1])
  rw [edge,div_pow,Real.sq_sqrt hh,upper,inv_pow,div_eq_inv_mul]

theorem coeff_zero (z : ℂ) : z • (0 : Op N) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply,zero_apply,smul_zero]

theorem zero_coeff (A : Op N) : (0:ℂ) • A = 0 := zero_smul ℂ A

theorem one_coeff (A : Op N) : (1:ℂ) • A = A := one_smul ℂ A

theorem edge_left (hn : 0 < N) (j l : ℕ) :
    star (Spin.plane N 1)*Spin.plane N 1*sector N j l =
      ((edge N j l:ℂ)^2) • sector N j l := by
  by_cases h : sector N j l = 0
  · rw [h,mul_zero,coeff_zero]
  rw [raise_norm,←Complex.ofReal_pow,edge_sq (Or.inl (sector_valid hn h))]

theorem edge_right (hn : 0 < N) (j l : ℕ) :
    Spin.plane N 1*star (Spin.plane N 1)*sector N (j+1) l =
      ((edge N j l:ℂ)^2) • sector N (j+1) l := by
  by_cases h : sector N (j+1) l = 0
  · rw [h,mul_zero,coeff_zero]
  rw [lower_norm,lower_next,←Complex.ofReal_pow,edge_sq (Or.inr (sector_valid hn h))]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
