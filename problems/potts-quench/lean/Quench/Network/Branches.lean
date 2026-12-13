module

public import Quench.Network.Coin

/-!
# One step of the comparison with a surviving independent record

In an ordered pair of trials, opening in the lower configuration
also opens in the upper one. The connection probability is then at
least its previous average. This preserves the product bound.
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable [Finite V] [DecidableEq E]

theorem branches {b p t d₀ d₁ c₀ c₁ w₀ w₁ u₀ u₁ : ℝ}
    (hb : 0 ≤ b) (hp : b ≤ p) (ht : p ≤ t) (ht' : t ≤ 1)
    (hd : d₁ ≤ d₀) (hc : c₀ ≤ c₁) (hc' : 0 ≤ c₁)
    (h₀ : u₀ - w₀ ≤ d₀*c₀) (h₁ : u₁ - w₀ ≤ d₀*c₁) (h₂ : u₁ - w₁ ≤ d₁*c₁) :
    (1-t)*u₀ + t*u₁ - ((1-p)*w₀ + p*w₁) ≤
      ((1-b)*d₀ + b*d₁)*((1-t)*c₀ + t*c₁) := by
  have hA := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht')
  have hB := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht)
  have hC := mul_le_mul_of_nonneg_left h₂ (hb.trans hp)
  have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hd)) hc'
  have hE := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hd))
    (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hc))
  linarith

theorem reveal_step {d₀ d₁ : ℝ} (he : e ∉ T)
    (h : r ≤ s) (hd : d₁ ≤ d₀)
    (h₀ : P.prob s T a - P.prob r T a ≤ d₀ * P.prob s T (a.1,x))
    (h₁ : P.prob (s ⊔ wire (P.ends e)) T a - P.prob r T a ≤
      d₀ * P.prob (s ⊔ wire (P.ends e)) T (a.1,x))
    (h₂ : P.prob (s ⊔ wire (P.ends e)) T a - P.prob (r ⊔ wire (P.ends e)) T a ≤
      d₁ * P.prob (s ⊔ wire (P.ends e)) T (a.1,x)) :
    P.prob s (insert e T) a - P.prob r (insert e T) a ≤
      ((1-P.coin e)*d₀+P.coin e*d₁) * P.prob s (insert e T) (a.1,x) := by
  rw [P.prob_insert he,P.prob_insert he,P.prob_insert he]
  exact branches (P.coin_mem e).1 (P.chance_bound _ _ _).1
    ((P.same).chance ((P.same).probability _ h _)) (P.chance_mem _ _ _).2.le hd
    ((P.same).probability _ le_sup_left _) (P.prob_mem _ _ _).1 h₀ h₁ h₂

end Quench.FK.Slices
end
