module

public import Squeezing.GraphEnergyGaussianBalancePacketTwirl

@[expose] public section

/-!
# Compressing a spin observable to the common charge register

The charge decomposition acts isometrically on physical vectors.
Consequently every contraction on the physical spin space is among
the allowed tests on the padded space, with the same pairing against
a physical state.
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

variable {T A X Y B : Op N} {w : Magnet N} {β a z : ℝ}

open ChargeWave (phase_add norm_phase phase_lipschitz)
variable {f : w.Frame} {t : ℝ}


namespace Ladders

variable (s : Ladders N)

def chart (T : Op N) (i j : ℕ) := star (s.U i)*T*s.U j

theorem chart_gram (hc : Commute (jz N) T) (j k : ℕ) :
    s.chart (s.preparedState T) j k = s.block T j*star (s.block T k) := by
  rw [chart]
  have he : star (s.U j)*s.preparedState T*s.U k =
      star (s.U j)*(C N j*s.preparedState T*C N k)*s.U k := by
    simp only [←mul_assoc,s.target_star]
    rw [mul_assoc _ (C N k),s.target]
  rw [he,s.prepared_block hc,block,block,star_mul,star_mul,star_mul,star_star]
  simp only [mul_assoc]

theorem chart_density (h : Law f β T) (hq : w.Q = jz N) :
    marginal (s.block T) = ∑ j ∈ range (N+1), s.block (base w.H β) j := by
  have hc := h.commutes
  rw [hq] at hc
  simp only [marginal,s.block_star,←s.block_mul _ hc,h.density]

theorem chart_isometry (x : Space N) :
    ∑ i ∈ range (N+1), ‖star (s.U i) x‖^2 = ‖x‖^2 := by
  have he (i : ℕ) : ‖star (s.U i) x‖^2 = (⟪C N i x,x⟫_ℂ).re := by
    rw [←s.onto,mul_apply_eq_comp,←ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.star_eq_adjoint,norm_square]
  simp only [he,←Complex.re_sum,←sum_inner,←sum_apply,C_sum,one_apply_eq_self,norm_square]

theorem cross_orthogonal (h : j ≠ k) : star (s.U j)*s.U k = 0 := by
  rw [←s.target_star j,←s.target k,mul_assoc,←mul_assoc (C N j),C_mul h,zero_mul,mul_zero]

def gather (x : ℕ → Space N) := ∑ j ∈ range (N+1), s.U j (x j)

theorem gather_bound (x : ℕ → Space N) :
    ‖s.gather x‖^2 ≤ ∑ j ∈ range (N+1), ‖x j‖^2 := by
  rw [←s.chart_isometry]
  apply sum_le_sum
  intro j hj
  rw [gather,map_sum,sum_eq_single_of_mem j hj]
  · have hh (A : Op N) (x : Space N) (ha : ‖A‖ ≤ 1) : ‖A x‖ ≤ ‖x‖ :=
      (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    exact pow_le_pow_left₀ (norm_nonneg _) ((hh _ _ (by rw [Magnet.star_norm]; exact s.U_norm j)).trans
      (hh _ _ (s.U_norm j))) 2
  intro k _ hk
  rw [←mul_apply_eq_comp,s.cross_orthogonal hk.symm,zero_apply]

theorem chart_contracts (h : ‖A‖ ≤ 1) : Contracts (s.chart A) := by
  intro x
  have he (i : ℕ) : ∑ j ∈ range (N+1), s.chart A i j (x j) =
      star (s.U i) (A (s.gather x)) := by
    simp only [chart,gather,mul_apply_eq_comp,map_sum]
  simp only [he,s.chart_isometry]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)) 2).trans (s.gather_bound x)

theorem chart_read (A T : Op N) : read (s.chart A) (s.chart T) = basisTrace (A*T) := by
  have he (i j : ℕ) :
      basisTrace (s.chart A i j * s.chart T j i) =
        basisTrace (C N i*A*C N j*T) := by
    simp only [chart,←mul_assoc]
    rw [cyclic _ (s.U i)]
    simp only [←mul_assoc,s.onto]
    rw [mul_assoc _ (s.U j),s.onto]
  simp only [read,he,←trace_finset,←sum_mul,←mul_sum,C_sum,mul_one,one_mul]

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
