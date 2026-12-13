module

public import Mbl.Front.Scales

/-!
# From successful annuli to a dense sequence on the logarithmic scale

An eventual bound by the square root of the trial index on the waiting time
suffices for lengths of the form 2^(m^2).
-/

@[expose] public section
noncomputable section

namespace Mbl.Front

open Filter Real
open scoped Topology

variable {k : ℕ → ℕ}

lemma waiting (hk : StrictMono k)
    (hg : ∀ᶠ j in atTop, k (j+1) ≤ k j + ⌈Real.sqrt (k j : ℝ)⌉₊ + 2) :
    Tendsto (fun j => (k (j+1) : ℝ) / k j) atTop (𝓝 1) := by
  have h : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [h.eventually (eventually_gt_atTop 0)] with j hj
    exact hb.trans_le ((le_div_iff₀ hj).mpr (by
      rw [one_mul]
      exact_mod_cast (hk (Nat.lt_succ_self j)).le))
  · have hb' : 0 < b-1 := by linarith
    filter_upwards [hg, h.eventually (eventually_gt_atTop 0),
      h.eventually (eventually_gt_atTop (6/(b-1))),
      h.eventually (power_margin (show (1:ℝ)/2 < 1 by norm_num) (2/(b-1)))]
      with j hkj hj h6 hp
    rw [rpow_one, ← sqrt_eq_rpow, div_mul_eq_mul_div] at hp
    have hn := Nat.ceil_lt_add_one (sqrt_nonneg (k j : ℝ))
    have hm : (k (j+1) : ℝ) ≤ k j + (⌈Real.sqrt (k j : ℝ)⌉₊ : ℝ) + 2 := by
      exact_mod_cast hkj
    apply (div_lt_iff₀ hj).mpr
    linarith [(div_le_iff₀ hb').mp hp, (div_lt_iff₀ hb').mp h6]

lemma log_trial (m : ℕ) : log ((↑(2^(m^2) : ℕ)) : ℝ) = (m : ℝ)^2 * log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_pow]

/-- The deterministic conclusion needed from the sequence of successful trials. -/
theorem trials (hk : StrictMono k)
    (hg : ∀ᶠ j in atTop, k (j+1) ≤ k j + ⌈Real.sqrt (k j : ℝ)⌉₊ + 2) :
    Scales (fun j => ((↑(2^((k j)^2) : ℕ)) : ℝ)) where
  grows := by
    have hm : StrictMono (fun j => (2^((k j)^2) : ℕ)) := by
      intro i j hij
      apply Nat.pow_lt_pow_right (by norm_num)
      exact Nat.pow_lt_pow_left (hk hij) (by norm_num)
    exact tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  ratio := by
    have hh := (waiting hk hg).pow 2
    rw [one_pow] at hh
    have h2 : 0 < log 2 := log_pos (by norm_num)
    simp_rw [log_trial, mul_div_mul_right _ _ h2.ne', ← div_pow]
    exact hh

end Mbl.Front
