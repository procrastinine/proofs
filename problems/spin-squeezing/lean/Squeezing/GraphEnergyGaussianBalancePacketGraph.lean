module

public import Squeezing.GraphEnergyGaussianBalancePacketMoments
public import Squeezing.GraphEnergyGaussianConcentration
public import Squeezing.GraphEnergyGaussianBalanceGraph

@[expose] public section

/-!
# A finite-volume packet bound for easy-plane graphs

The graph pressure controls the charge and spin-length errors. To use
this bound at a specified time, the only remaining estimate is the
transport cost of the corresponding amplitude.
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
variable {K : ℕ → ℕ → Op N} {d : ℕ → ℂ} {e : ℝ}


def fitPrice (θ C D m e x : ℝ) :=
  projectionCost θ * (2*(fitCost θ * (4*e+2*Real.exp θ*x) + chargePrice C*x)) *
    (2/m^2) + projectionCost θ * (shortPrice C D m*x)

theorem fit_price (hn : 0 < N) (ht : 0 < β*a) (G : Mat N) (C : ℝ) (hm₀ : 0 < m) (hu : hs T^2 = 1)
    (hp : chargeCost T ≤ chargePrice C * rate G^2)
    (he : N * energy w β a T ≤ e) :
    packetCost w β a T / (N*m^2/2) ≤
      projectionCost (β*a) * (2*(fitCost (β*a) * (4*e+2*Real.exp (β*a)*(rate G^2/N)) +
        chargePrice C*(rate G^2/N))) * (2/m^2) := by
  have hN : 0 < (N:ℝ) := by positivity
  have hm := div_le_div_of_nonneg_right hp hN.le
  rw [mul_div_assoc] at hm
  have hs : Gaussian.step N^2 ≤ rate G^2/N := by
    rw [step_sq,←one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (rate_one hn G)) hN.le
  have hc : 4*N*energy w β a T + 2*Real.exp (β*a)*Gaussian.step N^2 ≤
      4*e + 2*Real.exp (β*a)*(rate G^2/N) := by
    rw [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
      (mul_le_mul_of_nonneg_left hs (by positivity))
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hc (fitCost_pos ht).le) hm) (by norm_num : (0:ℝ) ≤ 2))
    (projectionCost_pos ht).le) (by positivity : 0 ≤ 2/m^2)
  apply le_trans _ hh
  apply le_of_eq
  rw [packetCost,hu,mul_one]
  field_simp

theorem Ladders.thermal_fit (s : Ladders N) (h : Law f β T)
    (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hm : 0 < m)
    (hq : w.Q = jz N) (hA : w.A = Spin.plane N 1)
    (hp : chargeCost T ≤ chargePrice C * rate G^2)
    (hs : shortMass (N*m^2/2) T ≤ shortPrice C D m * (rate G^2/N))
    (he : N * energy w β a T ≤ e) :
    sqNorm (centered (β*a) (s.block T)) ≤ fitPrice (β*a) C D m e (rate G^2/N) := by
  have ht := mul_pos hβ ha
  have hc := h.commutes
  rw [hq] at hc
  apply (s.fit_cutoff hn hβ ha (by positivity : 0 < (N:ℝ)*m^2/2) hq hA hc).trans
  exact add_le_add (fit_price hn ht G C hm h.unit hp he)
    (mul_le_mul_of_nonneg_left hs (projectionCost_pos ht).le)

def tailCost (J Jz β c : ℝ) :=
  cost (multiplier (β*J/2) (width (β*J/2) c)) (β*(J-Jz)/2)

def graphFit (J Jz β c m e x : ℝ) :=
  fitPrice (β*(J-Jz)) (tailCost J Jz β c) (radialCost (β*J/2) (β*Jz/2) c) m e x

theorem Ladders.graph_fit (s : Ladders N) {b : (system J Jz G).Frame}
    (h : Law b β T) (hr : Regular G 0) (hg : Gap G c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (he : N * energy (system J Jz G) β (J-Jz) T ≤ e) :
    sqNorm (centered (β*(J-Jz)) (s.block T)) ≤ graphFit J Jz β c m e (rate G^2/N) := by
  have ha := sub_pos.mpr hj
  have ht := half_pos (mul_pos hβ ha)
  have hu := axial_moment b hr hg hn hc hβ hz hj hm ht.le le_rfl
  exact s.thermal_fit h hn hβ ha h₀ rfl rfl (h.charge_price rfl hn
    (fourth_moment b hn ht hu)) (h.short_price rfl hn ht h₀ hu
      (gibbs_concentration hr hg hn hc hβ hz hj hm)) he

theorem Ladders.graph_packet (s : Ladders N) {b : (system J Jz G).Frame}
    (hd : Weight N d) (hk : Contracts K)
    (h : Law b β T) (hr : Regular G 0) (hg : Gap G c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (he : N * energy (system J Jz G) β (J-Jz) T ≤ e) :
    deviation K d (β*(J-Jz)) (s.block T) ≤ angleCost (β*(J-Jz))
      (graphFit J Jz β c m e (rate G^2/N)) :=
  angle_bound hd hk hn (mul_pos hβ (sub_pos.mpr hj)) ((s.totalHS h.commutes).trans h.unit)
    (s.graph_fit h hr hg hn hc hβ hz hj hm h₀ he)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
