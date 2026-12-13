module

public import Quench.Thermal.Towers.Convergence

/-!
# Absolute sums near a shifted pole

An absolute value loses cancellation in a signed column. An arbitrarily
small extra power absorbs this loss. The estimate is uniform in the
initial level and also applies to the Fourier series of a singular
test before removing its cutoff.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {d t : ℝ}

private theorem two_powers {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hd : d ∈ Ioo 0 1) (hu : t < 1-d) :
    max x y ^ t * (x ^ (d-1) / y) ≤ x ^ (t+d-2) + y ^ (t+d-2) := by
  rcases hy.eq_or_lt with rfl|hp
  · rw [div_zero,mul_zero]
    positivity
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    apply le_add_of_le_of_nonneg _ (rpow_pos_of_pos hp _).le
    calc
      y ^ t * (x ^ (d-1) / y) = y ^ (t-1) * x ^ (d-1) := by
        rw [rpow_sub_one hp.ne'];ring
      _ ≤ x ^ (t-1) * x ^ (d-1) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hx h (by linarith [hd.1]))
          (rpow_pos_of_pos hx _).le
      _ = x ^ (t+d-2) := by rw [← rpow_add hx]; congr 1;ring
  rw [max_eq_left h]
  apply le_add_of_nonneg_of_le (rpow_pos_of_pos hx _).le
  calc
    x ^ t * (x ^ (d-1) / y) = x^(t+(d-1)) / y := by rw [rpow_add hx,mul_div_assoc]
    _ ≤ y^(t+(d-1)) / y := div_le_div_of_nonneg_right
      (rpow_le_rpow_of_nonpos hp h (by linarith)) hp.le
    _ = y^(t+d-2) := by rw [← rpow_sub_one hp.ne'];congr 1;ring

private theorem pole_scale (a : ℝ) (i j : ℕ) :
    J i ≤ (2 + |a|) * max (J j) |(j:ℝ)+(a-i)| := by
  have he := le_max_left (J j) |(j:ℝ)+(a-i)|
  have hh := le_max_right (J j) |(j:ℝ)+(a-i)|
  have hu := le_mul_of_one_le_right (abs_nonneg a) ((one_le_J j).trans he)
  have hv := (neg_le_abs ((j:ℝ)+(a-i))).trans hh
  unfold J at *
  linarith [le_abs_self a]

private def shifted (a s : ℝ) (n : ℤ) := |(n:ℝ)+a| ^ s

private theorem shifted_sum (a : ℝ) {s : ℝ} (hs : s < -1) : Summable (shifted a s) := by
  refine ((Real.summable_one_div_int_add_rpow a (-s)).mpr (by linarith)).congr fun n => ?_
  rw [rpow_neg (abs_nonneg _),one_div,inv_inv]
  rfl

private theorem pole_bound (a : ℝ) (hd : d ∈ Ioo 0 1) (ht : 0 < t) (hu : t < 1-d) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, J i ^ t * |betaTerm d (a-i) j| ≤
      C * (J j ^ (t+d-2) + shifted a (t+d-2) (j-i)) := by
  obtain ⟨B,hB,hb⟩ := (R_power hd.1 zero_lt_one).upper
  refine ⟨B * (2+|a|)^t,by positivity,fun i j => ?_⟩
  have h := rpow_le_rpow (J_pos i).le (pole_scale a i j) ht.le
  rw [mul_rpow (by positivity) ((J_pos j).le.trans (le_max_left _ _))] at h
  have hi := J_pos i
  have hj := J_pos j
  rw [betaTerm,abs_div,abs_of_pos (R_pos hd.1 zero_lt_one j),shifted,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,show (j:ℝ)-i+a=j+(a-i) by ring]
  have hh := two_powers hj (abs_nonneg ((j:ℝ)+(a-i))) hd hu
  refine (mul_le_mul h (div_le_div_of_nonneg_right (hb j) (abs_nonneg _))
    (div_nonneg (R_pos hd.1 zero_lt_one j).le (abs_nonneg _)) (by positivity)).trans ?_
  rw [mul_div_assoc B]
  exact le_trans (by apply le_of_eq;ring) (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ B*(2+|a|)^t))

def betaAbs (d a : ℝ) (i : ℕ) := ∑' j, |betaTerm d (a-i) j|

theorem betaAbs_bound (a : ℝ) (hd : d ∈ Ioo 0 1) (ht : 0 < t) (hu : t < 1-d) :
    Bound (fun i => J i ^ (-t)) (betaAbs d a) := by
  obtain ⟨C,hC,h⟩ := pole_bound a hd ht hu
  have hs : t+d-2 < -1 := by linarith
  have hu := shifted_sum a hs
  have hp (i : ℕ) : 0 ≤ J i ^ (t+d-2) := (rpow_pos_of_pos (J_pos i) _).le
  have hq (n : ℤ) : 0 ≤ shifted a (t+d-2) n := rpow_nonneg (abs_nonneg _) _
  refine Bound.of_nonneg (C := C * ((∑' j, J j ^ (t+d-2)) + ∑' n, shifted a (t+d-2) n))
    (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    (mul_nonneg hC.le (add_nonneg (tsum_nonneg hp) (tsum_nonneg hq))) fun i => ?_
  rw [rpow_neg (J_pos i).le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos (J_pos i) _),
    mul_comm,betaAbs,← tsum_mul_left]
  have hin : Function.Injective (fun j : ℕ => (j:ℤ)-i) := by
    intro m n hh
    dsimp at hh;omega
  have hv : Summable (fun j : ℕ => shifted a (t+d-2) ((j:ℤ)-i)) := hu.comp_injective hin
  have hb := ((betaTerm_sum hd (a-i)).abs.mul_left (J i^t)).tsum_le_tsum (h i)
    (((summable_J hs).add hv).mul_left C)
  refine hb.trans ?_
  rw [tsum_mul_left,(summable_J hs).tsum_add hv]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (hv.tsum_le_tsum_of_inj _ hin (fun _ _ => hq _) (fun _ => le_rfl) hu)) hC.le

end Quench.Tower
end
