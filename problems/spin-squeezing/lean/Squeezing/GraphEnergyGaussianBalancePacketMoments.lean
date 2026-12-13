module

public import Squeezing.GraphEnergyGaussianBalancePacketRadius

@[expose] public section

/-!
# Thermal charge moments in the packet estimate

The cost of removing a length cutoff is quadratic in the graph
rate. This bound uses the exponential charge moment only for the
short-spin event and for the fourth charge moment.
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

variable {f : w.Frame} {G : Mat N} {D C m R J Jz c : ℝ}


def chargePrice (C : ℝ) := 20 * (1+(2*C^2+C))
def shortPrice (C D m : ℝ) := (1+C)*(4*D/m^4) + C

theorem charge_scalar (x : ℝ) : (1+x^2)*(2+|x|)^2 ≤ 20*(1+x^4) := by
  have hu : (2+|x|)^2 ≤ 8+2*x^2 := by nlinarith [sq_abs x,sq_nonneg (2-|x|)]
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+x^2)).trans
  nlinarith only [sq_nonneg (x^2-1),sq_nonneg (x^2)]

theorem Law.charge_price (h : Law f β T) (hq : w.Q = jz N) (hn : 0 < N)
    (ht : moment f β 4 ≤ (2*C^2+C) * rate G^2) :
    chargeCost T ≤ chargePrice C * rate G^2 := by
  rw [chargeCost]
  have he := h.charge_total hq (fun q => (1+q^2)*(2+|q|)^2)
  simp only [normWeight,←mul_assoc]
  rw [he]
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (charge_scalar (charge f i)) (f.prob_pos β i).le).trans
  simp only [mul_left_comm (f.prob β _) (20:ℝ),←mul_sum]
  simp only [mul_add,mul_one,sum_add_distrib,f.prob_sum]
  rw [chargePrice]
  have hr : 1 ≤ rate G^2 := one_le_pow₀ (rate_one hn G)
  unfold moment at ht
  linarith only [hr,ht]

theorem Law.short_price (h : Law f β T) (hq : w.Q = jz N) (hn : 0 < N)
    (hz : 0 < z) (hm : 0 < m)
    (ht : ∑ i, f.prob β i * Real.exp (z*charge f i^2) ≤ Real.exp (D*rate G))
    (hr : Mixed.mean (base w.H β) ((Gaussian.radial N m)^2) ≤ C * rate G) :
    shortMass (N*m^2/2) T ≤ shortPrice (cost D z) C m * (rate G^2/N) := by
  have hp : 0 < (N:ℝ) := by positivity
  have hh : star (Gaussian.radial N m) = Gaussian.radial N m :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (radial_symm _ _)
  rw [←h.mean hh] at hr
  have hs : hs (short N (N*m^2/2) * T)^2 ≤ (4*C/m^4)*(rate G/N) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)*m^4/4)
    exact ((radius_gap hn m T).trans hr).trans_eq (by field_simp)
  have he := rate_one hn G
  have hq' := one_le_pow₀ he (n:=2)
  have hc : 0 ≤ cost D z := by unfold cost; positivity
  have hg : 0 ≤ rate G := zero_le_one.trans he
  apply (h.short_cost hq _ hn hz ht).trans
  have hu : 1+cost D z*rate G ≤ (1+cost D z)*rate G := by linarith only [he]
  have hd : Gaussian.step N^2 ≤ rate G^2/N := by
    rw [step_sq,←one_div]
    exact div_le_div_of_nonneg_right hq' hp.le
  exact (add_le_add (mul_le_mul hu hs (sq_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hd hc)).trans_eq (by rw [shortPrice]; ring)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
