import Kpz.ThermalTransport.LogPower
import Kpz.ThermalTransport.BlockStack

/-!
# A common choice of block width and scattering depth

Taking the square of the logarithm absorbs every exponential tail
with a fixed positive rate. A single choice works uniformly in the
auxiliary spins and in the ambient chain length.
-/

noncomputable section
open Filter Real Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block

namespace Kpz.ThermalTransport

def blockWidth (U : ℕ) := ⌈log (U:ℝ)^2⌉₊

def smallError (U : ℕ) := ((U:ℝ)^10)⁻¹

theorem smallError_nonneg (U : ℕ) : 0 ≤ smallError U := by unfold smallError; positivity

theorem LogPower.width : LogPower fun U _ => (blockWidth U:ℝ) :=
  (LogPower.logarithm.pow 2).ceiling

theorem blockWidth_large (a : ℕ) : ∀ᶠ U : ℕ in atTop, a ≤ blockWidth U := by
  filter_upwards [LogPower.log_large a,LogPower.log_large 1] with U ha hu
  exact (Nat.cast_le (α := ℝ)).mp (ha.trans
    ((le_self_pow₀ hu (by decide : 2 ≠ 0)).trans (Nat.le_ceil _)))

theorem blockWidth_small : ∀ᶠ U : ℕ in atTop, blockWidth U ≤ U := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (ev_logpow_rpow_le 1 2 zero_lt_one one_pos)] with U hu
  exact Nat.ceil_le.mpr (by simpa using hu)

theorem blockWidth_pow {z : ℝ} (hz : 1 < z) (p : ℕ) :
    ∀ᶠ U : ℕ in atTop, (U:ℝ)^p ≤ z^blockWidth U := by
  have hz₀ := zero_lt_one.trans hz
  have h := log_pos hz
  filter_upwards [LogPower.log_large (p/log z),eventually_ge_atTop 1] with U hu hU
  have h₁ : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have h₂ := log_nonneg h₁
  rw [← log_le_log_iff (by positivity : 0 < (U:ℝ)^p) (by positivity : 0 < z^blockWidth U),
    log_pow,log_pow]
  calc
    _ ≤ (log (U:ℝ)*log z) * log U :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp hu) h₂
    _ = log (U:ℝ)^2 * log z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) h.le

theorem blockWidth_decay {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) :
    ∀ᶠ U : ℕ in atTop, θ^blockWidth U ≤ smallError U := by
  rcases hθ.eq_or_lt with rfl|h
  · filter_upwards [blockWidth_large 1] with U hu
    rw [zero_pow (by omega : blockWidth U ≠ 0)]
    exact smallError_nonneg _
  filter_upwards [blockWidth_pow (one_lt_inv₀ h |>.mpr hθ') 10,eventually_ge_atTop 1] with U hu hU
  have h₁ : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  rw [inv_pow] at hu
  exact (le_inv_comm₀ (by positivity : 0 < (U:ℝ)^10) (pow_pos h (blockWidth U))).mp hu

theorem blockWidth_tail {z : ℝ} (hz : 1 < z) :
    ∀ᶠ U : ℕ in atTop, (U:ℝ)^4 ≤ z^blockWidth U * (smallError U)^2 := by
  filter_upwards [blockWidth_pow hz 24,eventually_ge_atTop 1] with U hu hU
  have h₁ : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  unfold smallError
  field_simp

namespace Renewal

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

theorem simultaneous (S : Scale (Z η β)) :
    ∃ z z' : ℝ, 1 < z ∧ 1 < z' ∧ ∀ᶠ U : ℕ in atTop,
      (∀ n : ℕ, n ≤ U^3 → ∑ js ∈ pieces n,
        (law η β S).conditioned n js * lengthCost z js ≤ z^blockWidth U*(smallError U)^2) ∧
      (∀ l r, ∑ u ∈ fitting l r, chance (law η β S) l r u * z'^Mark.width u ≤
        z'^blockWidth U * (smallError U)^2) := by
  let L := law η β S
  obtain ⟨z,C,hz,hC,hc⟩ := typical_composition L
  obtain ⟨z',D,hz',hD,hd⟩ := typical_mark L
  refine ⟨z,z',hz,hz',?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [blockWidth_tail hz,blockWidth_tail hz',ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop D),ht.eventually (eventually_ge_atTop 1)]
    with U hu hu' ha hb h₁
  constructor
  · intro n hn
    have hn' : (n:ℝ) ≤ (U:ℝ)^3 := by exact_mod_cast hn
    exact (hc n).trans ((mul_le_mul ha hn' (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      ((by ring : (U:ℝ)*U^3 = (U:ℝ)^4).trans_le hu))
  · exact fun l r => (hd l r).trans (hb.trans ((le_self_pow₀ h₁ (by decide)).trans hu'))

end Renewal
end Kpz.ThermalTransport
