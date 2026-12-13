module

public import Mbl.Probability.Front.Trials
public import Mbl.Front.Trials
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Radii for annular trials

Any increasing sequence with summable ratios of consecutive
radii suffices for clearing the inner boxes. At the specific
lengths 2^(m²), the square-root bound on waiting times also gives
the desired asymptotics on the logarithmic scale.
-/

@[expose] public section
noncomputable section

open Filter

namespace Mbl.Probability.Front

structure Radii (s : ℕ → ℕ) : Prop where
  mono : Monotone s
  grows : Tendsto s atTop atTop
  sum : Summable (fun m => (s (m-1) : ℝ) / s m)

namespace Radii

variable {s : ℕ → ℕ} (h : Radii s)

include h

lemma real_grows : Tendsto (fun m => (s m : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.grows

lemma step : ∀ᶠ m in atTop, 4*s (m-1) < s m := by
  filter_upwards [h.sum.tendsto_atTop_zero.eventually_lt_const
    (show (0 : ℝ) < 1/4 by norm_num), h.real_grows.eventually (eventually_gt_atTop 0)]
    with m hm hr
  have ht : 4*(s (m-1) : ℝ) < s m := by linarith [(div_lt_iff₀ hr).mp hm]
  exact_mod_cast ht

lemma annulus_step : ∀ᶠ m in atTop, 2*s (m-1) < s m := by
  filter_upwards [h.step] with m hm
  omega

lemma skip : ∀ᶠ m in atTop, ∀ n > m, 4*s m < s n := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h.step] with m hm
  rw [Nat.add_sub_cancel] at hm
  exact fun n hn => hm.trans_le (h.mono hn)

end Radii

def radius (m : ℕ) : ℕ := 2^(m^2)

theorem radius_strictMono : StrictMono radius := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.pow_lt_pow_left hij (by decide : 2 ≠ 0))

theorem radius_radii : Radii radius where
  mono := radius_strictMono.monotone
  grows := radius_strictMono.tendsto_atTop
  sum := by
    rw [← summable_nat_add_iff 1]
    apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num)).mul_left (1/2)).congr
    intro m
    simp only [radius, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (m+1)^2 = m^2 + 2*m + 1 by ring, pow_add, pow_add, pow_mul, div_pow]
    norm_num
    field_simp

theorem selected_scales {k : ℕ → ℕ} (hk : StrictMono k)
    (hg : ∀ j, k (j+1) ≤ k j + trialWidth (k j) + 1) :
    Mbl.Front.Scales (fun j => (radius (k j) : ℝ)) :=
  Mbl.Front.trials hk (Eventually.of_forall (fun j => (hg j).trans (Nat.le_succ _)))

end Mbl.Probability.Front
