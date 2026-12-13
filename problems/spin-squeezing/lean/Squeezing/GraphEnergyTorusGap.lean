module

public import Squeezing.GraphEnergyTorusMass

@[expose] public section

/-!
# The stochastic profile has a volume-independent gap

The shortest-distance lower bound and the normalization upper bound
give an explicit positive multiple of the uniform matrix off the
diagonal. No Fourier estimate is needed.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

variable {N d L : ℕ} [NeZero L] {p J a : ℝ}

def gap (d : ℕ) (p : ℝ) := min (1/2) ((d:ℝ)^(-p)/slowConstant d p)

theorem gap_pos (hd : 0 < d) (h : p < d) : 0 < gap d p :=
  lt_min (by norm_num) (div_pos (by positivity) (slow_pos hd h))

theorem gap_lt (d : ℕ) (p : ℝ) : gap d p < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

omit [NeZero L] in
theorem site_count_real (e : Fin N ≃ Point d L) : (N:ℝ) = (L:ℝ)^d := by
  exact_mod_cast site_count e

theorem lower_bond (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (h : p < d) {i j : Fin N} (hij : i ≠ j) :
    gap d p / N ≤ profile e p i j := by
  have hx : e i - e j ≠ 0 := sub_ne_zero.mpr (e.injective.ne hij)
  have hL' := side_pos hL
  have hn : 0 < (L:ℝ)^d := by positivity
  have hg := gap_pos hd h
  have hs := slow_pos hd h
  have hc : gap d p * slowConstant d p ≤ (d:ℝ)^(-p) :=
    (le_div_iff₀ hs).mp (min_le_right _ _)
  rw [profile_apply,site_count_real e,div_le_div_iff₀ hn (mass_pos hd hL hp)]
  refine (mul_le_mul_of_nonneg_left (mass_slow hd hL hp h) hg.le).trans ?_
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (L:ℝ)^((d:ℝ)-p))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (weight_lower hp hx) hn.le)
  rw [sub_eq_add_neg,Real.rpow_add hL',Real.rpow_natCast,
    Real.mul_rpow (Nat.cast_nonneg _) hL'.le]
  ring

theorem regular (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (h : p < d) : Regular (profile e p) (gap d p) :=
  ⟨profile_symm e _,profile_rows e hd hL hp,profile_hollow e _,fun _ _ =>
    lower_bond e hd hL hp h⟩

theorem upper (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (h : p < d) (ha : 0 ≤ a) (hJ : a ≤ J) :
    Upper (residual (profile e p) a) (J-J*gap d p) := by
  have hn : 0 < N := by rw [site_count e]; positivity
  exact (regular e hd hL hp h).residual_upper hn (gap_lt _ _).le ha hJ

theorem bounded (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (h : p < d) (ha : 0 ≤ a) (hJ : a ≤ J) :
    Bounded (residual (profile e p) a) J := by
  have hn : 0 < N := by rw [site_count e]; positivity
  exact (regular e hd hL hp h).residual_bounded hn (gap_pos hd h).le (gap_lt _ _).le ha hJ

end Squeezing.GraphEnergy.Torus
