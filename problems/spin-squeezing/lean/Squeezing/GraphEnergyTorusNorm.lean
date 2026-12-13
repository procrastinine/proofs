module

public import Squeezing.GraphEnergyTorusGap

@[expose] public section

/-!
# The squared Frobenius norm of the power-law profile

There are three estimates, separated at half the dimension. We also
give a continuous family of polynomial envelopes, so that the cost can
be compared to any power of volume without splitting at the marginal
logarithm.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

variable {N d L : ℕ} [NeZero L] {p q : ℝ}

theorem mass_nonneg (d L : ℕ) [NeZero L] (p : ℝ) : 0 ≤ mass d L p :=
  sum_nonneg fun _ _ => weight_nonneg p _

theorem frob_base (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p) :
    frob (profile e p) ≤
      (L:ℝ)^(2*p-d)*mass d L (2*p)/(lower d p)^2 := by
  have hl := side_pos hL
  have hc := lower_pos hd p
  have hw := mass_lower hd hL hp
  have hv : 0 < lower d p * (L:ℝ)^((d:ℝ)-p) := by positivity
  rw [profile_frob,site_count_real e]
  refine (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (mass_nonneg _ _ _))
    (pow_pos hv 2) (pow_le_pow_left₀ hv.le hw 2)).trans_eq ?_
  rw [div_eq_div_iff (pow_pos hv 2).ne' (sq_pos_of_pos hc).ne',mul_pow,
    ←Real.rpow_mul_natCast hl.le,show ((d:ℝ)-p)*↑(2:ℕ) = d-(2*p-d) by push_cast; ring]
  have he : (L:ℝ)^(2*p-d)*(L:ℝ)^((d:ℝ)-(2*p-d)) = (L:ℝ)^d := by
    rw [←Real.rpow_add hl,add_sub_cancel,Real.rpow_natCast]
  linear_combination -(mass d L (2*p)*(lower d p)^2) * he

theorem frob_below (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p)
    (h : 2*p < d) : frob (profile e p) ≤ slowConstant d (2*p)/(lower d p)^2 := by
  refine (frob_base e hd hL hp).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (mass_slow hd hL (by positivity) h)
    (by positivity : 0 ≤ (L:ℝ)^(2*p-d))).trans_eq ?_
  rw [mul_left_comm,←Real.rpow_add (side_pos hL),show 2*p-d+((d:ℝ)-2*p)=0 by ring,
    Real.rpow_zero,mul_one]

theorem frob_border (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p)
    (h : 2*p = d) :
    frob (profile e p) ≤ (8:ℝ)^d*(1+depth d L)/(lower d p)^2 := by
  refine (frob_base e hd hL hp).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  rw [h,sub_self,Real.rpow_zero,one_mul]
  exact mass_border _ _

theorem frob_above (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p)
    (h : (d:ℝ) < 2*p) :
    frob (profile e p) ≤ (L:ℝ)^(2*p-d)*fastConstant d (2*p)/(lower d p)^2 :=
  (frob_base e hd hL hp).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mass_fast L h) (by positivity)) (sq_nonneg _))

def envelope (d : ℕ) (p q : ℝ) :=
  (d:ℝ)^(q-2*p)*fastConstant d q/(lower d p)^2

theorem envelope_pos (hd : 0 < d) (h : (d:ℝ) < q) (p : ℝ) :
    0 < envelope d p q := by
  have ha := fast_pos h
  have hb := lower_pos hd p
  unfold envelope
  positivity

theorem frob_envelope (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p)
    (h : (d:ℝ) < q) (hq : 2*p ≤ q) :
    frob (profile e p) ≤ envelope d p q * (L:ℝ)^(q-d) := by
  have hm := (mass_interpolate (d:=d) (L:=L) hq).trans (mul_le_mul_of_nonneg_left
    (mass_fast L h) (by positivity))
  refine (frob_base e hd hL hp).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (L:ℝ)^(2*p-d))) (sq_nonneg _)).trans_eq ?_
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),envelope]
  have he : (L:ℝ)^(2*p-d)*(L:ℝ)^(q-2*p) = (L:ℝ)^(q-d) := by
    rw [←Real.rpow_add (side_pos hL),show 2*p-d+(q-2*p)=q-d by ring]
  rw [←he]
  ring

end Squeezing.GraphEnergy.Torus
