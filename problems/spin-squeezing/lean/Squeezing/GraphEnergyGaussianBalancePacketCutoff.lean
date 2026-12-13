module

public import Squeezing.GraphEnergyGaussianBalancePacketAngle

@[expose] public section

/-!
# Discarding short ladders

On long ladders the square of the length weight pays for the desired
cutoff. On the other ladders, projection in the charge coordinate
costs at most a constant times their original weighted mass.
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

variable {K : ℕ → ℕ → Op N}
variable {d : ℕ → ℂ} {θ : ℝ}


def short (N : ℕ) (R : ℝ) :=
  scale N (fun l => if GraphSpin.value N l ≤ N*R then 1 else 0)

def shortMass (R : ℝ) (T : Op N) := sqNorm (fun j => short N R * T * C N j)

variable {R : ℝ}

theorem short_hs (R : ℝ) (T : Op N) : hs (short N R*T)^2 ≤ hs T^2 := by
  apply le_trans (b:=1^2*hs T^2) _ (by simp)
  apply scale_hs
  intro l
  split <;> simp

theorem long_weight (hn : 0 < N) (hR : 0 < R) (l : ℕ) (h : N*R < GraphSpin.value N l) :
    R ≤ lengthWeight N l^2 := by
  have hh := radius_nonneg N l
  rw [lengthWeight,add_sq]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [radius,mul_pow,Real.sq_sqrt (by linarith [show 0 < (N:ℝ)*R by positivity]),
    step_sq,←div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm]
  exact h.le

theorem split_weight (hn : 0 < N) (hR : 0 < R) (T : Op N) :
    hs T^2 ≤ hs (W N*T)^2/R + hs (short N R*T)^2 := by
  rw [W,short,scale_rows,scale_rows,sum_div,←sum_add_distrib,←rows T]
  apply sum_le_sum
  intro l _
  split
  · rw [one_pow,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,le_div_iff₀ hR,mul_comm]
  exact mul_le_mul_of_nonneg_right (long_weight hn hR l (by linarith)) (sq_nonneg _)

theorem fit_cut (hn : 0 < N) (ht : 0 < θ) (hR : 0 < R) (X : ℕ → Op N) :
    sqNorm (centered θ X) ≤ sqNorm (fun j => W N*centered θ X j)/R +
      projectionCost θ * sqNorm (fun j => short N R*X j) := by
  have he := projection_bound hn ht (fun i => short N R*X i) (0:Op N)
  rw [show remainder θ (fun i => short N R*X i) 0 = (fun i => short N R*X i)
    from funext fun i => by rw [remainder,coeff_zero,sub_zero]] at he
  apply le_trans _ (add_le_add le_rfl he)
  unfold sqNorm
  rw [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [center_left]
  exact (mul_le_mul_of_nonneg_left (split_weight hn hR _) (normWeight_pos N j).le).trans_eq
    (by ring)

theorem short_commute (N : ℕ) (R : ℝ) : Commute (jz N) (short N R) := by
  change jz N * short N R = short N R * jz N
  have hc (l : ℕ) : Commute (P N l) (jz N) := P_commute l (Rotational.total_spin N).z
  simp only [short,scale,mul_sum,sum_mul,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,
    (hc _).eq]

namespace Ladders

variable (s : Ladders N)

theorem short_block (R : ℝ) (T : Op N) (j : ℕ) :
    short N R * s.block T j = s.block (short N R * T) j := by
  have he : Commute (short N R) (s.U j) := by
    change short N R*s.U j = s.U j*short N R
    simp only [short,scale,mul_sum,sum_mul,GibbsSymmetry.scalar_mul,
      GibbsSymmetry.mul_scalar,(s.commutes _ _).eq]
  have hs : star (s.U j) * short N R = short N R * star (s.U j) := by
    simpa only [short,scale_star,star_mul] using congrArg star he.eq
  simp only [block,←mul_assoc,hs]

theorem short_mass (R : ℝ) (hc : Commute (jz N) T) :
    sqNorm (fun j => short N R*s.block T j) = shortMass R T := by
  simp only [sqNorm,shortMass,s.short_block,s.blockHS _
    ((short_commute N R).mul_right hc)]

theorem fit_cutoff (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hR : 0 < R)
    (hq : w.Q = jz N) (hA : w.A = Spin.plane N 1) (hc : Commute (jz N) T) :
    sqNorm (centered (β*a) (s.block T)) ≤ packetCost w β a T / R +
      projectionCost (β*a) * shortMass R T := by
  apply (fit_cut hn (mul_pos hβ ha) hR _).trans
  rw [s.short_mass R hc]
  exact add_le_add (div_le_div_of_nonneg_right
    (s.fit_left hn hβ ha hq hA hc) hR.le) le_rfl

theorem packet_cutoff (hd : Weight N d) (h : Contracts K)
    (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hR : 0 < R) (hq : w.Q = jz N)
    (hA : w.A = Spin.plane N 1) (hc : Commute (jz N) T) (hu : hs T^2 = 1) :
    deviation K d (β*a) (s.block T) ≤ angleCost (β*a)
      (packetCost w β a T / R + projectionCost (β*a) * shortMass R T) :=
  angle_bound hd h hn (mul_pos hβ ha) ((s.totalHS hc).trans hu)
    (s.fit_cutoff hn hβ ha hR hq hA hc)

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
