module

public import Squeezing.GraphEnergyGaussianBalancePacketGraph
public import Squeezing.GraphEnergyGaussianBalancePacketDisplacement

@[expose] public section

/-!
# Gibbs packet transport from a measured torque bound

The estimate uses the two Cartesian torques for the nonuniform part
of the interaction. It requires neither a thermodynamic limit nor a
positive lower bound on the transverse spin.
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


theorem width_sum (w : Magnet N) (β : ℝ) (T : Op N) :
    gibbs w.H (Magnet.width T) β =
      thermal w.H T β^2 + thermal w.H (star T) β^2 := by
  rw [Magnet.width,gibbs_add,thermal_sq w.hH,thermal_sq w.hH,star_star]

theorem motion_width (hn : 0 < N) (hβ : 0 ≤ β) (ha : 0 < a)
    (hQ : ‖w.Q‖ ≤ (N:ℝ)/2) (t : ℝ) :
    energy w β a (amplitude w β a t) ≤
      4*(price β a^2+t^2) * gibbs w.H (Magnet.width (Balance.remainder w a)) β := by
  have hd (i : w.frame.ι) : shift N a (w.frame.charge i) ≤ a :=
    (le_abs_self _).trans ((shift_bound hn (charge_bound w.frame hQ i) _).trans_eq
      (abs_of_pos ha))
  have h₁ := error_bound w.frame hβ ha.le hd
  have hu : thermal w.H (Balance.remainder w a) β^2 ≤
      gibbs w.H (Magnet.width (Balance.remainder w a)) β := by
    rw [width_sum w]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (motion_energy _ _ _ _).trans
  have he := sq_nonneg (hs (error w β a)-|t| * thermal w.H (Balance.remainder w a) β)
  have hv := mul_le_mul_of_nonneg_left hu (sq_nonneg t)
  rw [←sq_abs t] at hv ⊢
  linarith only [he,h₁,hv]

theorem graph_width (G : Mat N) (J Jz β : ℝ) :
    gibbs (xxz 0 J Jz G) (Magnet.width
      (Balance.remainder (system J Jz G) (J-Jz))) β =
      ((N:ℝ)⁻¹)^2 * gibbs (xxz 0 J Jz G) (Magnet.width (residue J Jz G)) β := by
  let w := system J Jz G
  have he : Balance.remainder w (J-Jz) = (((N:ℝ)⁻¹:ℝ):ℂ) • residue J Jz G := by
    change Balance.remainder (probe J Jz 1 G) (J-Jz) = _
    rw [graph_remainder,one_mul]
  change gibbs w.H (Magnet.width (Balance.remainder w (J-Jz))) β =
    _ * gibbs w.H (Magnet.width (residue J Jz G)) β
  rw [he,width_sum w,width_sum w,star_const,Complex.star_def,Complex.conj_ofReal,
    thermal_smul w.hH,thermal_smul w.hH,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,mul_add]

theorem torque_energy (ht : TorqueBound G J Jz β R) (hn : 0 < N) (hβ : 0 ≤ β)
    (hj : Jz < J) (t : ℝ) :
    N*energy (system J Jz G) β (J-Jz) (amplitude (system J Jz G) β (J-Jz) t) ≤
      32*(price β (J-Jz)^2+t^2) * (R^2/N) := by
  have he := motion_width (w:=system J Jz G) hn hβ (sub_pos.mpr hj)
    (graph_charge G J Jz 1) t
  have hh : gibbs (system J Jz G).H (Magnet.width
      (Balance.remainder (system J Jz G) (J-Jz))) β ≤ ((N:ℝ)⁻¹)^2 * (8*R^2) :=
    (graph_width G J Jz β).trans_le
      (mul_le_mul_of_nonneg_left ht.residue_square (sq_nonneg _))
  apply (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
    (Nat.cast_nonneg _)).trans_eq
  field_simp
  ring

def movingPrice (J Jz β c x y : ℝ) :=
  (32*torqueCost J Jz β c^2)*(price β (J-Jz)^2*x+y)

theorem graph_energy (h : Regular G 0) (hg : Gap G c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (t : ℝ) :
    N*energy (system J Jz G) β (J-Jz) (amplitude (system J Jz G) β (J-Jz) t) ≤
      movingPrice J Jz β c (rate G^2/N) (t^2*rate G^2/N) := by
  have ht : TorqueBound G J Jz β (torqueCost J Jz β c*rate G) :=
    WeightedTorque.thermal h hg hc hz hj hβ hm hn
  exact (torque_energy ht hn hβ.le hj t).trans_eq (by rw [movingPrice]; ring)

theorem Ladders.moving_packet (s : Ladders N) (hd : Weight N d) (hk : Contracts K)
    (h : Regular G 0) (hg : Gap G c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (t : ℝ) :
    deviation K d (β*(J-Jz)) (s.block (amplitude (system J Jz G) β (J-Jz) t)) ≤
      angleCost (β*(J-Jz)) (graphFit J Jz β c m
        (movingPrice J Jz β c (rate G^2/N) (t^2*rate G^2/N)) (rate G^2/N)) :=
  s.graph_packet hd hk (amplitude_law (system J Jz G).frame β (J-Jz) t)
    h hg hn hc hβ hz hj hm h₀ (graph_energy h hg hn hc hβ hz hj hm t)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
