module

public import Squeezing.GraphEnergyGaussianBalancePacketWeights
public import Squeezing.GraphEnergyGaussianBalancePacketTail
public import Squeezing.GraphEnergyGaussianBalancePacketRadius

@[expose] public section

/-!
# A test for charge and length pairs that cannot occur

A charge larger than the spin length has zero probability for every
physical density matrix. In contrast, a product of a Gaussian charge
and an auxiliary state gives that event positive probability whenever
enough of the auxiliary mass lies on short ladders.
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

variable {R θ : ℝ} {d : ℕ → ℂ}


def forbidden (N : ℕ) (R : ℝ) (i j : ℕ) :=
  if i = j ∧ R < coordinate N i^2 then short N R else 0

theorem forbidden_read (R : ℝ) (H : ℕ → ℕ → Op N) :
    read (forbidden N R) H =
      ∑ j ∈ range (N+1), if R < coordinate N j^2 then
        basisTrace (short N R * H j j) else 0 := by
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single_of_mem j hj]
  · simp only [forbidden,true_and]
    split <;> simp [basisTrace]
  intro k _ hk
  simp [forbidden,hk.symm,basisTrace]

theorem forbidden_contracts (N : ℕ) (R : ℝ) : Contracts (forbidden N R) := by
  intro x
  apply sum_le_sum
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · rw [forbidden]
    split
    · exact pow_le_pow_left₀ (norm_nonneg _) (((short N R).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (short_norm _ _))) 2
    simp
  intro j _ hj
  simp [forbidden,hj.symm]

theorem no_length (hn : 0 < N) (hj : R < coordinate N j^2)
    (hl : GraphSpin.value N l ≤ N*R) : spin N l < |site N j| := by
  rw [coordinate,mul_pow,step_sq,←div_eq_inv_mul,lt_div_iff₀ (by positivity : 0 < (N:ℝ))]
    at hj
  by_contra! he
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hu
  rw [GraphSpin.value] at hl
  nlinarith only [hj,hu,hl,(abs_nonneg _).trans he]

theorem short_absent (hn : 0 < N) (hj : R < coordinate N j^2) :
    C N j * short N R = 0 := by
  apply P_ext
  intro l
  rw [short,mul_assoc,scale_P,GibbsSymmetry.mul_scalar,zero_mul]
  split
  · have hs := sector_zero hn (no_length hn hj (l:=l) (by assumption))
    rw [sector] at hs
    rw [hs,coeff_zero]
  rw [Complex.ofReal_zero,zero_coeff]

theorem short_trace (R : ℝ) (T : Op N) :
    (basisTrace (short N R*(T*star T))).re = hs (short N R*T)^2 := by
  rw [hs_sq,star_mul,show star (short N R) = short N R from scale_star _ _,
    mul_assoc (star T),←mul_assoc (short N R) (short N R) T,short_idem,cyclic (star T),mul_assoc]

namespace Ladders

variable (s : Ladders N)

theorem forbidden_zero (hn : 0 < N) (T : Op N) (R : ℝ) :
    read (forbidden N R) (s.chart T) = 0 := by
  rw [forbidden_read]
  apply sum_eq_zero
  intro j _
  split
  · next h =>
      have he : s.U j*short N R = 0 := by
        have hs : short N R*s.U j = s.U j*short N R := by
          simp only [short,scale,mul_sum,sum_mul,GibbsSymmetry.scalar_mul,
            GibbsSymmetry.mul_scalar,(s.commutes _ _).eq]
        have ht : short N R*C N j = 0 :=
          (C_commute j (short_commute N R)).symm.eq.trans (short_absent hn h)
        rw [←hs,←s.target j,←mul_assoc,ht,zero_mul]
      rw [chart,cyclic (short N R),mul_assoc,he,mul_zero]
      simp [basisTrace]
  rfl

theorem marginal_trace (hc : Commute (jz N) T) (R : ℝ) :
    (basisTrace (short N R * marginal (s.block T))).re = hs (short N R*T)^2 := by
  rw [marginal,mul_sum,trace_finset,Complex.re_sum]
  simp only [short_trace,s.short_block,s.totalHS ((short_commute N R).mul_right hc)]

end Ladders


theorem product_diagonal (hd : ∀ i, ‖d i‖=1) (θ : ℝ) (A : Op N) (j : ℕ) :
    product d θ A j j = (probability N θ j:ℂ) • A := by
  rw [product,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,
    hd,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem forbidden_product (hd : ∀ i, ‖d i‖=1) (θ R : ℝ) (A : Op N) :
    (read (forbidden N R) (product d θ A)).re =
      tail N θ R * (basisTrace (short N R*A)).re := by
  rw [forbidden_read,Complex.re_sum,tail,sum_mul]
  apply sum_congr rfl
  intro i _
  split
  · rw [product_diagonal hd,GibbsSymmetry.mul_scalar,trace_smul,Complex.re_ofReal_mul]
  rw [Complex.zero_re,zero_mul]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
