module

public import Squeezing.GraphSpinAnglePeak
public import Squeezing.GraphDynamicsBounds

@[expose] public section

/-!
# Scalar and traceless parts of the microscopic generator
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

theorem map_left (j l : ℕ) : P N l * mapTo s j l = mapTo s j l := by
  rw [mapTo,←mul_assoc,(s.commutes j l).eq,mul_assoc,P_idem]

theorem map_right (j l : ℕ) : star (mapTo s j l) * P N l = star (mapTo s j l) := by
  simpa only [star_mul,P_star] using congrArg star (map_left s j l)

theorem record_block (T : Op N) (j k l : ℕ) :
    record s T j k l = star (mapTo s j k) * (P N k*T*P N l) * mapTo s j l := by
  rw [←mul_assoc,←mul_assoc,map_right,mul_assoc _ (P N l),map_left,record]

theorem constant_zero (ht : Rotational T) (j : ℕ) (hk : k ≠ l) :
    record s T j k l = 0 := by
  rw [record_block,(P_commute k (rotational_commute ht)).eq,mul_assoc T,P_mul hk,
    mul_zero,mul_zero,zero_mul]

theorem rotational_link (ht : Rotational T) (hn : 0 < N) (hl : l ≤ N)
    (hp : 0 < step (spin N l) (chargeAt N j)) (k : ℕ) :
    record s T (j+1) k l = record s T j k l := by
  by_cases hk : k = l
  · subst k
    have hm : Commute T (raising N) :=
      ht.x.add_right (HybridQuench.commute_scalar ht.y.symm _).symm
    apply smul_right_injective (Op N) (Complex.ofReal_ne_zero.mpr hp.ne')
    change (step (spin N l) (chargeAt N j):ℂ) • record s T (j+1) l l =
      (step (spin N l) (chargeAt N j):ℂ) • record s T j l l
    rw [record,record]
    rw [←mul_scalar,←raise_map s hn j hl,←mul_assoc,mul_assoc _ T,hm.eq,
      ←mul_assoc,left_multiply (lower_map s hn j hl),scalar_mul,scalar_mul]
  rw [constant_zero s ht _ hk,constant_zero s ht _ hk]

theorem rotational_diff (ht : Rotational T) (hn : 0 < N) (hl : l ≤ N)
    (hs : 4 ≤ spin N l) (hq : |chargeAt N j| ≤ spin N l/4) (k : ℕ) :
    record s T (j+1) k l = record s T j k l := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hq
  exact rotational_link s ht hn hl (step_pos (by linarith) (by linarith)) k

theorem scalar_generator (hK : Rotational K) (J : ℝ) (x : Mat N) :
    Rotational (generator K J x x) := by
  have h := (hK.add ((deficit_rotational N).scalar (J/2))).add
    ((DiffuseSpin.isotropic x).scalar (-(1/2)))
  rw [Complex.ofReal_neg,scale_neg,←sub_eq_add_neg] at h
  exact h

theorem quad_eq (K : Op N) (J : ℝ) (x z : Mat N) :
    quad (z-x) = (4:ℂ) • generator K J x x + (2:ℂ) • generator K J z z -
      (6:ℂ) • generator K J x z := by
  simp only [quad,sub_eq_add_neg (a:=z),component_add,component_neg,generator,V,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  module

theorem quad_record (K : Op N) (J : ℝ) (x z : Mat N) (j k l : ℕ) :
    record s (quad (z-x)) j k l = (4:ℂ) • record s (generator K J x x) j k l +
      (2:ℂ) • record s (generator K J z z) j k l -
      (6:ℂ) • record s (generator K J x z) j k l := by
  rw [quad_eq K J]
  simp only [record,mul_sub,sub_mul,mul_add,add_mul,mul_scalar,scalar_mul]

theorem quad_step (hK : Rotational K) (hn : 0 < N) (hl : l ≤ N)
    (hs : 4 ≤ spin N l) (hq : |chargeAt N j| ≤ spin N l/4)
    (J : ℝ) (x z : Mat N) (k : ℕ) :
    ‖record s (quad (z-x)) (j+1) k l - record s (quad (z-x)) j k l‖ =
      6 * ‖record s (generator K J x z) (j+1) k l - record s (generator K J x z) j k l‖ := by
  rw [quad_record s K J,quad_record s K J,
    rotational_diff s (scalar_generator hK J x) hn hl hs hq,
    rotational_diff s (scalar_generator hK J z) hn hl hs hq,sub_sub_sub_cancel_left,
    show ∀ X Y : Op N, (6:ℂ) • X - (6:ℂ) • Y = (6:ℂ) • (X-Y) from fun X Y => by module,
    norm_smul,Complex.norm_ofNat,norm_sub_rev]

end Squeezing.GraphSpin.Angle
