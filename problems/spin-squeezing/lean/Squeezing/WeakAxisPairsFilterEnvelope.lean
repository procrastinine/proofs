module

public import Squeezing.WeakAxisPairsFilterHeight

@[expose] public section

/-!
# A common bound on the two detector errors

On a charge subspace the error has weights bounded by a common
function of the spin deficit and the squared charge. Its squared
norm can therefore be summed over those subspaces without losing
a factor of the volume.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Filter

open GraphDynamics
open GraphSpin (P P_commute Band)
open GraphSpin.Angle (shift shift_star shift_image shift_source shift_norm P_shift)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_idem C_star C_charge P_C P_star Ladders)
open RotationSpectrum.Magnet (star_norm)
variable {p u z r : ℕ} {H K : Op N}
variable (s : Ladders N)

open ProductEnergy (raising Charged)
open GraphEnergy.Gaussian.Balance (site_next)
open GraphEnergy.Gaussian.Balance.Packet (C_mul C_zero)
open GraphSpin.Angle (charge_sum charge_parseval neutral_sum Step)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site

open GraphSpin.Angle (matrixElement height)
variable {T : Op N}

def envelope (N : ℕ) :=
  shifted N 1 + (((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2

theorem envelope_commute (N : ℕ) : Commute (jz N) (envelope N) :=
  (weight_commute _ (Rotational.total_spin N).z).symm.add_right
    (commute_scale ((Commute.refl _).pow_right _) _)

theorem envelope_charge (hz : C N z v = v) :
    ((jz N)^2) v = ((chargeAt N z ^ 2:ℝ):ℂ) • v := by
  have hq : jz N v = (chargeAt N z:ℂ) • v := by
    conv_lhs => rw [←hz,←mul_apply_eq_comp,C_charge,smul_apply,hz]
  rw [sq,mul_apply_eq_comp,hq,map_smul,hq,smul_smul,Complex.ofReal_pow,sq]

theorem envelope_block (hz : C N z v = v) (l : ℕ) :
    P N l (envelope N v) = (((l:ℝ)+1+(chargeAt N z)^2/N:ℝ):ℂ) • P N l v := by
  rw [envelope,add_apply,smul_apply,map_add,map_smul,shifted,P_weight,
    envelope_charge hz,map_smul,div_eq_inv_mul,smul_smul,←Complex.ofReal_mul]
  simp only [Complex.ofReal_add]
  module

theorem envelope_norm (v : Space N) :
    ‖envelope N v‖ ≤ ‖shifted N 1 v‖+‖((jz N)^2) v‖/N := by
  rw [envelope,add_apply,smul_apply]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹),
    div_eq_inv_mul]

theorem block_shift (p u z : ℕ) (v : Space N) :
    ‖P N p (shift s u z v)‖ ≤ ‖P N p v‖ := by
  rw [←mul_apply_eq_comp,(P_shift s u z p).eq,mul_apply_eq_comp]
  exact ((shift s u z).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (shift_norm s u z))

theorem block_error (ht : Step s T p u z) (hz : C N z v = v) (l : ℕ) :
    P N l ((T-profile s u z) v) =
    ((height N p l-(N:ℝ)/2*weightAt N l:ℝ):ℂ) • P N l (shift s u z v) := by
  rw [sub_apply,ht.read s hz,profile,smul_apply,←(window_shift s u z).eq,
    mul_apply_eq_comp,map_sub,map_smul,window,matrixElement,P_weight,P_weight,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  module

theorem envelope_transfer (hn : 0 < N) (ht : Step s T p u z) (hz : C N z v = v) :
    ‖(T-profile s u z) v‖ ≤ 8*‖envelope N v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←GraphDynamics.resolution,←GraphDynamics.resolution (envelope N v),mul_sum]
  refine sum_le_sum fun l hl => ?_
  have h := profile_error hn (Nat.le_of_lt_succ (mem_range.mp hl)) ht.edge
  rw [block_error s ht hz,envelope_block hz,norm_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by positivity : 0 ≤ (l:ℝ)+1+(chargeAt N z)^2/N),←mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  exact (mul_le_mul h (block_shift s l u z v) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)


theorem edge_small (hn : 0 < N) (hz : C N z v = v) (he : z = 0 ∨ z = N) :
    (N:ℝ)*‖v‖ ≤ 8*‖envelope N v‖ := by
  have hp : (0:ℝ) < N := by positivity
  have hq : (chargeAt N z)^2/N = N/4 := by
    rcases he with rfl|rfl <;> simp only [GraphEnergy.Gaussian.Balance.site,Nat.cast_zero] <;>
      field_simp <;> ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,←GraphDynamics.resolution v,←GraphDynamics.resolution (envelope N v),
    mul_sum,mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [envelope_block hz,norm_smul,Complex.norm_real,Real.norm_eq_abs,hq,mul_pow,sq_abs,
    ←mul_assoc,←mul_pow (8:ℝ)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ?_ 2) (sq_nonneg _)
  linarith only [hp,Nat.cast_nonneg (α:=ℝ) l]

theorem raising_norm (N : ℕ) : ‖raising N‖ ≤ N := by
  rw [raising]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul]
  have hy : ‖jy N‖ ≤ (N:ℝ)/2 := transverse_norm N 1 0 (by norm_num)
  linarith only [jx_norm N,hy]


theorem up_charge (hn : 0 < N) (hz : C N z v = v) (hz' : z ≤ N) :
    ‖(raising N-up s) v‖ ≤ 8*‖envelope N v‖ := by
  rw [sub_apply]
  rcases hz'.eq_or_lt with he|he
  · subst z
    have hu : up s v = 0 := by rw [←hz,←mul_apply_eq_comp,up_last,zero_apply]
    rw [hu,sub_zero]
    exact ((raising N).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (raising_norm N) (norm_nonneg _)).trans
      (edge_small hn hz (Or.inr rfl)))
  · have hu : up s v = profile s (z+1) z v := by
      conv_lhs => rw [←hz,←mul_apply_eq_comp,up_input s he]
    rw [hu,←sub_apply]
    exact envelope_transfer s hn (Step.up s hn z) hz

theorem down_charge (hn : 0 < N) (hz : C N z v = v) (hz' : z ≤ N) :
    ‖(star (raising N)-down s) v‖ ≤ 8*‖envelope N v‖ := by
  rw [sub_apply]
  cases z with
  | zero =>
    have hu : down s v = 0 := by rw [←hz,←mul_apply_eq_comp,down_first,zero_apply]
    rw [hu,sub_zero]
    refine ((star (raising N)).le_opNorm _).trans ?_
    rw [star_norm]
    exact (mul_le_mul_of_nonneg_right (raising_norm N) (norm_nonneg _)).trans
      (edge_small hn hz (Or.inl rfl))
  | succ z =>
    have hu : down s v = profile s z (z+1) v := by
      conv_lhs => rw [←hz,←mul_apply_eq_comp,down_input s (show z<N by omega)]
    rw [hu,←sub_apply]
    exact envelope_transfer s hn (Step.down s hn z) hz


theorem sum_charge {m : ℝ} (ht : Charged (jz N) T m)
    (he : ∀ z ≤ N, ∀ v : Space N, C N z v = v → ‖T v‖ ≤ 8*‖envelope N v‖)
    (v : Space N) :
    ‖T v‖ ≤ 8*(‖shifted N 1 v‖+‖((jz N)^2) v‖/N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_norm v) (by norm_num : (0:ℝ) ≤ 8))
  apply le_of_sq_le_sq _ (by positivity)
  rw [←neutral_sum (ht.neutral (GraphCost.axial_symmetric N)),mul_pow,
    ←charge_parseval (envelope N v),mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [←mul_apply_eq_comp (C N z),(C_commute z (envelope_commute N)).eq,mul_apply_eq_comp,
    ←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he z (Nat.le_of_lt_succ (mem_range.mp hz)) _
    (DFunLike.congr_fun (C_idem N z) v)) 2

theorem up_bound (hn : 0 < N) (v : Space N) :
    ‖(raising N-up s) v‖ ≤ 8*(‖shifted N 1 v‖+‖((jz N)^2) v‖/N) :=
  sum_charge (up_error s) (fun _ hz _ hv => up_charge s hn hv hz) v

theorem down_bound (hn : 0 < N) (v : Space N) :
    ‖(star (raising N)-down s) v‖ ≤ 8*(‖shifted N 1 v‖+‖((jz N)^2) v‖/N) :=
  sum_charge (down_error s) (fun _ hz _ hv => down_charge s hn hv hz) v

end Filter

end Pairs
end Squeezing.WeakAxis
