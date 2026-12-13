module

public import Squeezing.GraphEnergyTorusCubes
public import Squeezing.GraphEnergyMeanThreshold

@[expose] public section

/-!
# The inverse-dimension interaction lies in the weak-gap class

The ninth-eighths power of the raw kernel is summable. This bounds
the row mass above a cutoff that depends only on the normalization.
The coupling to the uniform mode can consequently tend to zero.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open Filter MeanField
variable {d L N : ℕ} [NeZero L]

def marginalScale (d L : ℕ) [NeZero L] := (mass d L d)^(1/8:ℝ)

theorem scale_positive (hd : 0 < d) (hL : 2 ≤ L) : 0 < marginalScale d L :=
  Real.rpow_pos_of_pos (mass_pos hd hL (Nat.cast_nonneg _)) _

theorem scale_power (d L : ℕ) [NeZero L] : (marginalScale d L)^8 = mass d L d := by
  rw [marginalScale,←Real.rpow_mul_natCast (mass_nonneg _ _ _)]
  norm_num

theorem border_regular (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) :
    Regular (profile e d) ((d:ℝ)^(-(d:ℝ))/(marginalScale d L)^8) := by
  refine ⟨profile_symm e _,profile_rows e hd hL (Nat.cast_nonneg _),profile_hollow e _,?_⟩
  intro i j hij
  have hx := weight_lower (Nat.cast_nonneg (α:=ℝ) d) (sub_ne_zero.mpr (e.injective.ne hij))
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Real.rpow_neg (Nat.cast_nonneg (α:=ℝ) L),Real.rpow_natCast,←div_eq_mul_inv] at hx
  rw [profile_apply,scale_power,site_count_real e,div_right_comm]
  exact div_le_div_of_nonneg_right hx (mass_nonneg _ _ _)

theorem weight_power {p : ℝ} {r : ℕ} (hr : r ≠ 0) (x : Point d L) :
    (weight p x)^r = weight (r*p) x := by
  by_cases h : x = 0
  · rw [h,weight_zero,weight_zero,zero_pow hr]
  rw [weight,weight,ite_eq_right h,ite_eq_right h,←Real.rpow_mul_natCast
    (zero_le_one.trans (radius_lower h)),show (-p)*(r:ℝ) = -(r*p) by ring]

omit [NeZero L] in
theorem ninth_bound {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (h : 1/b^32 < x^8/b^8) : x^8/b^8 ≤ x^9/b^5 := by
  have hh : 1 < x*b^3 := by
    by_contra! hu
    have he := pow_le_one₀ (by positivity) hu (n:=8)
    have ht : 1 < (x*b^3)^8 := by
      field_simp at h
      convert h using 1
      ring
    exact ht.not_ge he
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh.le (pow_nonneg hx 8)]

theorem heavy_profile (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (i j : Fin N) :
    heavy (profile e d) (marginalScale d L) i j ≤
      weight (9*(d:ℝ)/8) (e i-e j)/(marginalScale d L)^5 := by
  let x := e i-e j
  have h₈ : (weight ((d:ℝ)/8) x)^8 = weight d x := by
    rw [weight_power (by decide : 8 ≠ 0)]
    push_cast
    ring_nf
  have h₉ : (weight ((d:ℝ)/8) x)^9 = weight (9*(d:ℝ)/8) x := by
    rw [weight_power (by decide : 9 ≠ 0)]
    push_cast
    ring_nf
  rw [heavy_apply,profile_apply,←scale_power]
  change (if _ < weight d x / _ then _ else 0) ≤ weight _ x / _
  split
  · next h =>
      rw [←h₈] at h
      rw [←h₈,←h₉]
      exact ninth_bound (weight_nonneg _ _) (scale_positive hd hL) h
  exact div_nonneg (weight_nonneg _ _) (pow_nonneg (scale_positive hd hL).le _)

theorem heavy_row (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (i : Fin N) :
    ∑ j, heavy (profile e d) (marginalScale d L) i j ≤
      fastConstant d (9*(d:ℝ)/8)/(marginalScale d L)^5 := by
  have h : (d:ℝ) < 9*(d:ℝ)/8 := by linarith only [show (0:ℝ)<d by exact_mod_cast hd]
  apply (sum_le_sum fun j _ => heavy_profile e hd hL i j).trans
  rw [←sum_div,row_mass]
  exact div_le_div_of_nonneg_right (mass_fast _ h) (pow_nonneg (scale_positive hd hL).le _)

theorem borderline {n L : ℕ → ℕ} [∀ k, NeZero (L k)]
    (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (hn : Tendsto n atTop atTop)
    (hd : 0 < d) :
    WeakGap (n:=fun k => n k+2) (fun k => profile (e k) d)
      (fun k => heavy (profile (e k) d) (marginalScale d (L k)))
      (fun k => (d:ℝ)^(-(d:ℝ))/(marginalScale d (L k))^8)
      (fun k => fastConstant d (9*(d:ℝ)/8)/(marginalScale d (L k))^5) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [hn.eventually (eventually_ge_atTop (m^d))] with k hk
    by_contra! h
    have hx := Nat.pow_le_pow_left h.le d
    have hN := site_count (e k)
    omega
  have hb : Tendsto (fun k => marginalScale d (L k)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp (mass_grows hd hL)
  refine WeakGap.of_threshold (tendsto_atTop_mono (fun k => Nat.le_add_right _ 2) hn)
    hb (by positivity) (fast_pos (by linarith only [hd'] : (d:ℝ) < 9*d/8)).le ?_ ?_
  · exact Eventually.of_forall fun k => border_regular (e k) hd (side_two (e k))
  exact Eventually.of_forall fun k => heavy_row (e k) hd (side_two (e k))

end Squeezing.GraphEnergy.Torus
