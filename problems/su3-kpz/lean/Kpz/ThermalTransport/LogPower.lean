import Kpz.ThermalTransport.Cutoff

/-!
# Combining losses in the packet estimate

The bounds are polynomial in the number of sweeps and in the
logarithm of the common upper scale U. As U tends to infinity a
single power of their product suffices for any fixed list of bounds.
-/

noncomputable section
open Filter Real

namespace Kpz.ThermalTransport

def LogPower (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ e : ℕ, ∀ᶠ U : ℕ in atTop, ∀ m : ℕ, 1 ≤ m →
    0 ≤ f U m ∧ f U m ≤ (log (U:ℝ) * m)^e

namespace LogPower

variable {f g : ℕ → ℕ → ℝ}

theorem log_large (a : ℝ) : ∀ᶠ U : ℕ in atTop, a ≤ log (U:ℝ) :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop a)

theorem constant {a : ℝ} (ha : 0 ≤ a) : LogPower fun _ _ => a := by
  refine ⟨1,?_⟩
  filter_upwards [log_large a] with U hU
  intro m hm
  rw [pow_one]
  exact ⟨ha,hU.trans (le_mul_of_one_le_right (ha.trans hU) (by exact_mod_cast hm))⟩

theorem number : LogPower fun _ m => m := by
  refine ⟨1,?_⟩
  filter_upwards [log_large 1] with U hU
  intro m _
  rw [pow_one]
  exact ⟨Nat.cast_nonneg _,le_mul_of_one_le_left (Nat.cast_nonneg _) hU⟩

theorem logarithm : LogPower fun U _ => log U := by
  refine ⟨1,?_⟩
  filter_upwards [log_large 0] with U hU
  intro m hm
  rw [pow_one]
  exact ⟨hU,le_mul_of_one_le_right hU (by exact_mod_cast hm)⟩

theorem mul (hf : LogPower f) (hg : LogPower g) :
    LogPower fun U m => f U m * g U m := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,?_⟩
  filter_upwards [hp,hq] with U h₁ h₂
  intro m hm
  obtain ⟨ha,hb⟩ := h₁ m hm
  obtain ⟨hc,hd⟩ := h₂ m hm
  rw [pow_add]
  exact ⟨mul_nonneg ha hc,mul_le_mul hb hd hc (ha.trans hb)⟩

theorem add (hf : LogPower f) (hg : LogPower g) :
    LogPower fun U m => f U m + g U m := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨max p q + 1,?_⟩
  filter_upwards [hp,hq,log_large 2] with U h₁ h₂ hU
  intro m hm
  obtain ⟨ha,hb⟩ := h₁ m hm
  obtain ⟨hc,hd⟩ := h₂ m hm
  have he : 2 ≤ log (U:ℝ)*m := hU.trans
    (le_mul_of_one_le_right (by linarith) (by exact_mod_cast hm))
  have he' : 1 ≤ log (U:ℝ)*m := by linarith
  refine ⟨add_nonneg ha hc,?_⟩
  calc
    _ ≤ (log (U:ℝ)*m)^max p q + (log (U:ℝ)*m)^max p q := by
      exact add_le_add (hb.trans (pow_le_pow_right₀ he' (le_max_left ..)))
        (hd.trans (pow_le_pow_right₀ he' (le_max_right ..)))
    _ ≤ _ := by
      rw [← mul_two,pow_succ]
      exact mul_le_mul_of_nonneg_left he (pow_nonneg (by linarith) _)

theorem pow (hf : LogPower f) (p : ℕ) : LogPower fun U m => (f U m)^p := by
  obtain ⟨e,he⟩ := hf
  refine ⟨e*p,?_⟩
  filter_upwards [he] with U hU
  intro m hm
  obtain ⟨ha,hb⟩ := hU m hm
  rw [pow_mul]
  exact ⟨pow_nonneg ha _,pow_le_pow_left₀ ha hb _⟩

theorem smaller (hf : LogPower f)
    (h : ∀ᶠ U : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → 0 ≤ g U m ∧ g U m ≤ f U m) :
    LogPower g := by
  obtain ⟨e,he⟩ := hf
  refine ⟨e,?_⟩
  filter_upwards [he,h] with U hU hu
  intro m hm
  exact ⟨(hu m hm).1,(hu m hm).2.trans (hU m hm).2⟩

theorem ceiling (hf : LogPower f) : LogPower fun U m => (⌈f U m⌉₊:ℝ) := by
  obtain ⟨e,he⟩ := hf
  refine ((show LogPower f from ⟨e,he⟩).add (constant zero_le_one)).smaller ?_
  filter_upwards [he] with U hU
  intro m hm
  exact ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (hU m hm).1).le⟩

theorem buffer {K : ℝ} (hK : 0 < K) (P : ℕ) :
    LogPower fun U _ => (bufferLength K P 11 (U^8):ℝ) := by
  have h : 0 ≤ lengthFactor K P 11 := by unfold lengthFactor; positivity
  refine ((constant h).mul (logarithm.pow 2)).smaller ?_
  filter_upwards [eventually_ge_atTop 2,log_large 1] with U hU h₁
  intro _ _
  have hh := bufferLength_log hK P 11 hU h₁ (le_refl 8)
  exact ⟨Nat.cast_nonneg _,le_trans (le_add_of_nonneg_left (by norm_num)) hh⟩

end LogPower
end Kpz.ThermalTransport
