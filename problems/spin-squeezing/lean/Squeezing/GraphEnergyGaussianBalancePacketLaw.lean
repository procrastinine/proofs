module

public import Squeezing.GraphEnergyGaussianBalancePacketCutoff

@[expose] public section

/-!
# Amplitudes with the Gibbs weights

The phase of each entry in a joint energy and charge basis is
arbitrary. Its squared modulus is the Gibbs weight of that vector.
Changing the phases preserves every diagonal charge block of the
density matrix, even when it has off-diagonal spin-length entries.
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


def Law (f : w.Frame) (β : ℝ) (T : Op N) : Prop :=
  ∀ i, ∃ z : ℂ, T (f.B i) = z • f.B i ∧ ‖z‖^2 = f.prob β i

theorem root_law (f : w.Frame) (β : ℝ) : Law f β (gibbsRoot w.H β) := by
  intro i
  refine ⟨_,root_diagonal f β i,?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (f.prob_pos _ _).le]

namespace Law

variable {f : w.Frame} (h : Law f β T)
include h

theorem commutes : Commute w.Q T := by
  change w.Q*T = T*w.Q
  apply Velocity.on_basis f.B
  intro i
  obtain ⟨z,hz,_⟩ := h i
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hz,f.hq,map_smul,map_smul,hz,f.hq,smul_comm]

theorem entry (A : Op N) (i : f.ι) :
    ‖(A*T) (f.B i)‖^2 = f.prob β i * ‖A (f.B i)‖^2 := by
  obtain ⟨z,hz,hw⟩ := h i
  rw [mul_apply_eq_comp,hz,map_smul,norm_smul,mul_pow,hw]

theorem hs_weight (A : Op N) :
    hs (A*T)^2 = ∑ i, f.prob β i * ‖A (f.B i)‖^2 := by
  rw [hs_basis f.B]
  exact sum_congr rfl fun i _ => h.entry A i

theorem unit : hs T^2 = 1 := by
  simpa only [one_mul,one_apply_eq_self,f.B.norm_eq_one,one_pow,mul_one,f.prob_sum] using
    h.hs_weight 1

theorem gibbs (A : Op N) :
    hs (A*T)^2 = hs (A*gibbsRoot w.H β)^2 :=
  (h.hs_weight A).trans ((root_law f β).hs_weight A).symm

theorem mean (hA : star A = A) :
    hs (A*T)^2 = Mixed.mean (base w.H β) (A^2) := by
  rw [h.gibbs,hs_sq,star_mul,hA,root_star w.hH,Mixed.mean,base,sq]
  congr 1
  rw [mul_assoc,←mul_assoc A A,cyclic (gibbsRoot w.H β) (A * A * _)]
  rw [mul_assoc (A*A),cyclic (A*A)]

theorem charge_sum (hq : w.Q = jz N) (A : Op N) (g : ℝ → ℝ) :
    (∑ j ∈ range (N+1), g (coordinate N j)*hs (A*T*C N j)^2) =
      ∑ i, f.prob β i*(g (charge f i)*‖A (f.B i)‖^2) := by
  have hf := spin_lattice f hq
  simp only [C_slice f hq,hs_basis f.B,mul_sum,mul_apply_eq_comp (A*T),slice_level]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  obtain ⟨j,hj,he⟩ := hf i
  rw [sum_eq_single_of_mem j hj,ite_eq_left he,h.entry,charge,he,coordinate]
  · ring
  intro k _ hk
  rw [ite_eq_right (fun h => hk (site_injective N (h.symm.trans he)))]
  simp

theorem charge_total (hq : w.Q = jz N) (g : ℝ → ℝ) :
    (∑ j ∈ range (N+1), g (coordinate N j)*hs (T*C N j)^2) =
      ∑ i, f.prob β i*g (charge f i) := by
  simpa only [one_mul,one_apply_eq_self,f.B.norm_eq_one,one_pow,mul_one]
    using h.charge_sum hq 1 g

end Law

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
