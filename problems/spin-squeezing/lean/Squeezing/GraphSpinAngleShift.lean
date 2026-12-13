module

public import Squeezing.GraphSpinAngleIncrement
public import Squeezing.GraphEnergyGaussianBalancePacketBlocks

@[expose] public section

/-!
# The physical angular shift and its commutator
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

open GraphDynamics
open RotationSpectrum.Magnet (star_norm)
variable {p : Parameters} {K : Op N} {x z : Mat N} {r c : ℝ}

open GraphEnergy.Gaussian.Balance.Packet (C_commute)

def shift (i j : ℕ) := s.U i * star (s.U j)

theorem shift_star (i j : ℕ) : star (shift s i j) = shift s j i := by
  rw [shift,shift,star_mul,star_star]

theorem shift_norm (i j : ℕ) : ‖shift s i j‖ ≤ 1 := by
  rw [shift]
  refine ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (s.U_norm _))).trans ?_
  rw [star_norm]
  exact s.U_norm j

theorem shift_source (i j : ℕ) : shift s i j * C N j = shift s i j := by
  rw [shift,mul_assoc,s.target_star]

theorem shift_image (i j : ℕ) : C N i * shift s i j = shift s i j := by
  rw [shift,←mul_assoc,s.target]

theorem P_starU (j l : ℕ) : Commute (P N l) (star (s.U j)) := by
  simpa only [Commute,SemiconjBy,star_mul,P_star] using congrArg star (s.commutes j l).symm.eq

theorem P_shift (i j l : ℕ) : Commute (P N l) (shift s i j) :=
  (s.commutes i l).mul_right (P_starU s j l)

theorem read_block (T : Op N) (j k l : ℕ) :
    record s T j k l = star (s.U j) * (P N k*T*P N l) * s.U j := by
  rw [record,mapTo,mapTo,←(s.commutes j k).eq,←(s.commutes j l).eq,star_mul,P_star]
  simp only [mul_assoc]

theorem read_left (h : Commute (jz N) T) (i j k l : ℕ) :
    s.U i * record s T i k l * star (s.U j) = P N k*(T*shift s i j)*P N l := by
  rw [read_block,←mul_assoc,←mul_assoc,s.onto,←mul_assoc,←mul_assoc,
    ←(P_C N k i).eq,mul_assoc _ (C N i), (C_commute i h).eq,
    mul_assoc (P N k),mul_assoc _ (C N i),←(P_C N l i).eq,
    mul_assoc _ _ (s.U i),mul_assoc _ _ (s.U i),mul_assoc _ _ (s.U i),
    s.target]
  simp only [mul_assoc,←(P_shift s i j l).eq]
  rw [shift]

theorem read_right (h : Commute (jz N) T) (i j k l : ℕ) :
    s.U i * record s T j k l * star (s.U j) = P N k*(shift s i j*T)*P N l := by
  have hc : Commute (C N j) (P N k*T*P N l) :=
    ((P_C N k j).symm.mul_right (C_commute j h)).mul_right (P_C N l j).symm
  rw [read_block,mul_assoc,mul_assoc,mul_assoc,s.onto,←hc.eq,
    ←mul_assoc _ (C N j),s.target_star,←mul_assoc,←shift,
    ←mul_assoc _ _ (P N l),←mul_assoc _ _ T,←(P_shift s i j k).eq,mul_assoc (P N k)]

theorem read_current (h : Commute (jz N) T) (i j k l : ℕ) :
    ‖P N k*(T*shift s i j - shift s i j*T)*P N l‖ ≤
      ‖record s T i k l - record s T j k l‖ := by
  have he : P N k*(T*shift s i j - shift s i j*T)*P N l =
      s.U i * (record s T i k l - record s T j k l) * star (s.U j) := by
    rw [mul_sub,sub_mul,mul_sub,sub_mul,read_left s h,read_right s h]
  rw [he]
  refine ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [star_norm]; exact s.U_norm _))).trans ?_
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (s.U_norm _))

end Squeezing.GraphSpin.Angle
