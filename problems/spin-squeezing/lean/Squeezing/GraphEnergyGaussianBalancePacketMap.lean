module

public import Squeezing.GraphEnergyGaussianBalancePacketSpan

@[expose] public section

/-!
# The common-register map for all spin sectors

Adding the orthogonal spin ladders gives a map to each charge on
the physical Hilbert space. The formula also works on odd volumes
and on all the zero-dimensional sectors.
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


def link (N j : ℕ) := ∑ l ∈ range (N+1), rung N l j

theorem P_ext {X Y : Op N} (h : ∀ l, X*P N l = Y*P N l) : X = Y := by
  have hh := sum_congr (s₁:=range (N+1)) rfl fun l _ => h l
  rw [←mul_sum,←mul_sum,GraphSpin.P_sum,mul_one,mul_one] at hh
  exact hh

theorem D_P (N j l : ℕ) : D N j * P N l = (edge N j l:ℂ) • P N l := by
  rw [D,sum_mul,sum_eq_single l]
  · rw [GibbsSymmetry.scalar_mul,P_idem]
  · intro k _ hk
    rw [GibbsSymmetry.scalar_mul,P_mul hk,coeff_zero]
  intro h
  rw [GraphSpin.P_zero (by have := mt mem_range.mpr h; omega : N < 2*l),mul_zero]

theorem op_star_sum {α : Type} (s : Finset α) (A : α → Op N) :
    star (∑ i ∈ s, A i) = ∑ i ∈ s, star (A i) := star_sum s A

theorem D_star (N j : ℕ) : star (D N j) = D N j := by
  simp only [D,op_star_sum,star_const,Complex.star_def,Complex.conj_ofReal,P_star]

theorem P_D (N j l : ℕ) : P N l * D N j = (edge N j l:ℂ) • P N l := by
  simpa only [star_mul,P_star,D_star,star_const,Complex.star_def,Complex.conj_ofReal]
    using congrArg star (D_P N j l)

theorem link_center (N : ℕ) : link N (N/2) = C N (N/2) := by
  simp only [link,rung_center,sector,←mul_sum,GraphSpin.P_sum,mul_one]

theorem link_P (hn : 0 < N) (j l : ℕ) : link N j * P N l = rung N l j := by
  rw [link,sum_mul,sum_eq_single l]
  · exact right_rung hn l j
  · exact fun k _ hk => right_rung_zero hn hk.symm j
  intro h
  rw [rung_large hn (by have := mt mem_range.mpr h; omega : N<l),zero_mul]

theorem P_link (hn : 0 < N) (j l : ℕ) : P N l * link N j = rung N l j := by
  rw [link,mul_sum,sum_eq_single l]
  · exact left_rung hn l j
  · exact fun k _ hk => left_rung_zero hn hk.symm j
  intro h
  rw [rung_large hn (by have := mt mem_range.mpr h; omega : N<l),mul_zero]

theorem link_star_P (hn : 0 < N) (j l : ℕ) : star (link N j) * P N l = star (rung N l j) := by
  simpa only [star_mul,P_star] using congrArg star (P_link hn j l)

theorem link_onto (hn : 0 < N) (j : ℕ) : link N j * star (link N j) = C N j := by
  apply P_ext
  intro l
  rw [mul_assoc,link_star_P hn,←right_rung hn l j,star_mul,P_star,←mul_assoc,
    link_P hn,(rung_span hn l j).1]
  rfl

theorem link_initial (hn : 0 < N) (h : |site N j| ≤ spin N l) :
    star (link N j) * link N j * P N l = C N (N/2) * P N l := by
  rw [mul_assoc,link_P hn,←left_rung hn l j,←mul_assoc,link_star_P hn,
    (rung_span hn l j).2 h]
  rfl

def ladders (hn : 0 < N) : Ladders N where
  U := link N
  center := link_center N
  onto := link_onto hn
  initial _ _ := link_initial hn
  absent j l h := (link_P hn j l).trans (rung_zero hn h)
  commutes j l := (P_link hn j l).trans (link_P hn j l).symm
  raise j := by
    apply P_ext
    intro l
    rw [mul_assoc,link_P hn,mul_assoc,D_P,GibbsSymmetry.mul_scalar,link_P hn]
    exact (rung_edge hn l j).1
  lower j := by
    apply P_ext
    intro l
    rw [mul_assoc,link_P hn,mul_assoc,D_P,GibbsSymmetry.mul_scalar,link_P hn]
    exact (rung_edge hn l j).2

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
