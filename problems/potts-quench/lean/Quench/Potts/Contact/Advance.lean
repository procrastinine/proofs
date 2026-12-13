module

public import Quench.Potts.Contact.Reach

/-!
# An estimate between arbitrary macroscopic scales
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

/-- A spin weight of order the common normalization at the reference
length supplies a shorter starting circumference independent of N. -/
def Starts (f : Colour → ℝ) (c₀ : ℝ) :=
  ∃ α ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
    (∀ᶠ i in atTop, c₀ * ceiling f γ₀ (N i) ≤ meanSpin normalization f (N i)) →
      anchor f N α c

def Advances (f : Colour → ℝ) (c₀ : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ σ : ℕ, 0 < σ → ∀ᶠ n in atTop,
    c₀ * ceiling f γ₀ n ≤ meanSpin normalization f n →
      c * (σ:ℝ)^(-ρ) * ceiling f γ₀ n ≤ ceiling f γ₀ (σ*n)

theorem advance (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hu : 0 < U) (hU : Short f U) (h : Starts f c₀) : Advances f c₀ := by
  obtain ⟨α,hα,c,hc,h⟩ := h
  let D := cost*U*(1/α)^(7/10:ℝ)*k^γ₀
  have hd : 0 < D := by
    have h₀ := hα.1
    have ht := cost_pos
    unfold D
    positivity
  let C := 0.0002*c/D
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun σ hσ => ?_⟩
  by_contra he
  obtain ⟨N,hN,hn⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  push Not at hn
  have hA : Data f N U := ⟨hf,hv,hN,hu,hU⟩
  have hb := h N hN (.of_forall fun i => (hn i).1)
  have hσ' : 1 ≤ (σ:ℝ) := by exact_mod_cast hσ
  have hr : Ratio atTop (fun i => σ*N i) N (σ:ℝ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  have hh := hA.reach_bound hα.1 hα.2 hb hσ'
    (show 0 ≤ C*(σ:ℝ)^(-ρ) by positivity) hr (.of_forall fun i => (hn i).2.le)
  change 0.0004*c ≤ D*(σ:ℝ)^ρ * (C*(σ:ℝ)^(-ρ)) at hh
  rw [rpow_neg (Nat.cast_nonneg _)] at hh
  have h₁ := rpow_pos_of_pos (show (0:ℝ) < σ by positivity) ρ
  unfold C at hh
  field_simp at hh
  linarith

end Quench.Potts.Contact
end
