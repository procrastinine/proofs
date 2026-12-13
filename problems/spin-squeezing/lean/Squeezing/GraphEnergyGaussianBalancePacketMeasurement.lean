module

public import Squeezing.GraphEnergyGaussianBalancePacketCriterion

@[expose] public section

/-!
# Measuring spin length jointly with the charge

A bounded function of charge and spin length gives a contraction on
the full padded register. Reading it in the physical chart is exactly
the corresponding joint measurement on the original state.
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

variable {R θ t : ℝ} {F : ℕ → ℕ → ℝ}


theorem length_isometry (x : Space N) :
    ∑ l ∈ range (N+1), ‖P N l x‖^2 = ‖x‖^2 := by
  have he (l : ℕ) : ‖P N l x‖^2 = (⟪P N l x,x⟫_ℂ).re := by
    conv_rhs => rw [←P_idem N l,mul_apply_eq_comp,←ContinuousLinearMap.adjoint_inner_right,
      ←ContinuousLinearMap.star_eq_adjoint,P_star,norm_square]
  simp only [he,←Complex.re_sum,←sum_inner,←sum_apply,GraphSpin.P_sum,
    one_apply_eq_self,norm_square]

theorem scale_contracts (N : ℕ) {f : ℕ → ℝ} (h : ∀ l, |f l| ≤ 1) (x : Space N) :
    ‖scale N f x‖^2 ≤ ‖x‖^2 := by
  rw [←length_isometry (scale N f x),←length_isometry x]
  apply sum_le_sum
  intro l _
  rw [←mul_apply_eq_comp,P_scale,smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (h l)) 2

def diagonal (N : ℕ) (F : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if i=j then scale N (F i) else 0

theorem diagonal_contracts (N : ℕ) (h : ∀ i l, |F i l| ≤ 1) : Contracts (diagonal N F) := by
  intro x
  apply sum_le_sum
  intro i hi
  rw [sum_eq_single_of_mem i hi,diagonal,ite_eq_left rfl]
  · exact scale_contracts N (h i) _
  intro j _ hj
  simp [diagonal,hj.symm]

theorem diagonal_read (F : ℕ → ℕ → ℝ) (H : ℕ → ℕ → Op N) :
    read (diagonal N F) H =
      ∑ j ∈ range (N+1), basisTrace (scale N (F j)*H j j) := by
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single_of_mem j hj,diagonal,ite_eq_left rfl]
  intro k _ hk
  simp [diagonal,hk.symm,basisTrace]

theorem scale_read (f : ℕ → ℝ) (T : Op N) :
    (basisTrace (scale N f*T)).re =
      ∑ l ∈ range (N+1), f l*(basisTrace (P N l*T)).re := by
  simp only [scale,sum_mul,GibbsSymmetry.scalar_mul,trace_finset,Complex.re_sum,
    trace_smul,Complex.re_ofReal_mul]

namespace Ladders

variable (s : Ladders N)

theorem length_read (T : Op N) (j l : ℕ) :
    (basisTrace (P N l*s.chart T j j)).re = mean T (P N l*C N j) := by
  rw [chart,mean,cyclic T]
  simp only [←mul_assoc]
  rw [cyclic _ (s.U j)]
  simp only [←mul_assoc,←(s.commutes j l).eq]
  rw [mul_assoc _ (s.U j),s.onto]

theorem length_marginal (T : Op N) (l : ℕ) :
    (basisTrace (P N l*(∑ j ∈ range (N+1), s.block T j))).re = mean T (P N l) := by
  have he (j : ℕ) : (basisTrace (P N l*s.block T j)).re = mean T (P N l*C N j) :=
    s.length_read T j l
  simp only [mul_sum,trace_finset,Complex.re_sum,he]
  simp only [mean,←Complex.re_sum,←trace_finset,←mul_sum,C_sum,mul_one]

theorem diagonal_actual (hq : w.Q = jz N) (β t : ℝ) (F : ℕ → ℕ → ℝ) :
    (read (diagonal N F) (s.chart (s.output w β t))).re =
      ∑ j ∈ range (N+1), ∑ l ∈ range (N+1), F j l * gibbs w.H (P N l*C N j) β := by
  have hc (j l : ℕ) : Commute (jz N) (P N l*C N j) :=
    (P_commute l (casimir_charge N)).symm.mul_right (C_commute j (Commute.refl _)).symm
  simp only [diagonal_read,Complex.re_sum,scale_read,s.length_read,
    (s.output_twirl hq β t).2.2.2 _ (hc _ _)]

theorem diagonal_ideal (w : Magnet N) (β a t : ℝ) (F : ℕ → ℕ → ℝ) :
    (read (diagonal N F) (s.reference w β a t)).re =
      ∑ j ∈ range (N+1), ∑ l ∈ range (N+1),
        F j l*(probability N (β*a) j*gibbs w.H (P N l) β) := by
  simp only [diagonal_read,reference,Complex.re_sum,scale_read,
    product_diagonal (chirp_unit N a t),GibbsSymmetry.mul_scalar,
    trace_smul,Complex.re_ofReal_mul,s.length_marginal,base_mean w.hH]
  simp only [mul_sum,mul_left_comm (probability N (β*a) _)]

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
