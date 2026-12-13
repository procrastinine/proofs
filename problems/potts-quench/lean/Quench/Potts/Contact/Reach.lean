module

public import Quench.Potts.Contact.Orient
public import Quench.Potts.Contact.Rates

/-!
# Comparison with every fixed larger scale
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

open SpinTorus Three Three.Magnetic FK
open scoped Classical

variable {n m j : ℕ} {α γ δ K U c c₀ p q σ : ℝ} {N : ℕ → ℕ} {f : Colour → ℝ}

local notation "η" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ρ" => (29/30:ℝ)
local notation "κ" => (58/75:ℝ)
local notation "k" => (4/3:ℝ)

namespace Data

variable (h : Data f N U)
include h

theorem sequence (ha : 0 < α) (ha' : α < 1) :
    Sequence (fun n => limit f N (scale α n) (scale α (n+1)))
      (fun n => limit f N (scale α n) (scale α (n+2))) := by
  have hC := h.positive
  have hc := cost_pos
  refine ⟨fun n => h.limit_pos (scale_pos ha _) (smaller ha n)
    (by rw [consecutive]; linarith [scale_pos ha n]),?_,?_,
    cost*U*(1/α)^κ,by positivity,?_⟩
  · intro n
    rw [scale_second]
    exact h.limit_pos (q := scale α n*(16/9)) (scale_pos ha n) (by linarith [scale_pos ha n])
      (by linarith [scale_pos ha n])
  · intro b hb n
    rw [sub_add_cancel,sub_add_cancel]
    exact limit_four h ha hb n
  intro m
  rw [scale_second,mul_assoc (cost*U)]
  have hi := scale_pos ha (-(m:ℤ))
  exact (h.small (q := scale α (-m)*(16/9)) hi (scale_small ha'.le m) (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (backward_rate ha m) (by positivity))

theorem lower (ha : 0 < α) (ha' : α < 1) (hs : anchor f N α c) (n : ℕ) :
    0.0004*c ≤ (1.105^2)^n * limit f N (scale α n) (scale α (n+1)) := by
  have ht := (h.sequence ha ha').propagate n
  simp only [consecutive,scale_zero] at ht ⊢
  exact (mul_le_mul_of_nonneg_left (h.start ha hs) (by norm_num)).trans ht

theorem reach_bound (ha : 0 < α) (ha' : α < 1) (hs : anchor f N α c) (hσ : 1 ≤ σ)
    (hK : 0 ≤ K) {M : ℕ → ℕ} (hm : Ratio atTop M N σ)
    (hk : ∀ᶠ i in atTop, ceiling f γ₀ (M i) ≤ K * ceiling f γ₀ (N i)) :
    0.0004*c ≤ (cost*U*(1/α)^(7/10:ℝ)*k^γ₀)*σ^ρ*K := by
  obtain ⟨n,hn,hg⟩ := reach ha ha' hσ
  let p := scale α n
  have hp := scale_pos ha n
  have hσ' := zero_lt_one.trans_le hσ
  have hC := h.positive
  have hc := cost_pos
  have hf := h.limit_upper hp (smaller ha n) (by rw [consecutive]; linarith)
    hm hσ' (((width_ratio h.sizes hp).compare hm hn).mono fun _ hi => hi.le) hk
  have h₁ : σ/p ≤ k := (div_le_iff₀ hp).mpr hg
  have h₂ : (1.105^2)^n * p^η ≤ (1/α)^(7/10:ℝ) * σ^ρ :=
    (forward_rate ha n).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hp.le hn.le (by norm_num)) (by positivity))
  refine (h.lower ha ha' hs n).trans
    ((mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_)
  calc
    _ = cost*U * ((1.105^2)^n * p^η) * (σ/p)^γ₀ * K := by unfold p;ring
    _ ≤ cost*U * ((1/α)^(7/10:ℝ) * σ^ρ) * k^γ₀ * K := by
      have hp' : 0 < p := hp
      gcongr
    _ = _ := by ring

end Data

end Quench.Potts.Contact
end
