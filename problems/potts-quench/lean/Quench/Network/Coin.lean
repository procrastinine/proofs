module

public import Quench.FK.Exploration

/-!
# Independent edges dominated by the random-cluster model

The reference law has cluster weight one. This makes its conditional
probability independent of both the partition and the remaining edges.
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

namespace Model

variable (P)

/-- The reference process opens edge e with probability w/(q+w). -/
def coins : Model V E where
  q := 1
  one_le := le_rfl
  ends := P.ends
  odds e := P.odds e / P.q
  nonneg e := div_nonneg (P.nonneg e) P.q_pos.le

def coin (e : E) := P.odds e / (P.q + P.odds e)

theorem coins_weight (r : Setoid V) (ω : Finset E) :
    P.coins.weight r ω = P.coins.openProd ω := by simp [weight,coins]

theorem coins_mean (r : Setoid V) (T : Finset E) (f : Finset E → ℝ) :
    P.coins.mean r T f = P.coins.mean ⊥ T f := by
  simp only [mean,Z,total,coins_weight]

theorem coins_chance (r : Setoid V) (T : Finset E) (e : E) :
    P.coins.chance r T e = P.coin e := by
  simp only [chance,factor,coins,sub_self,zero_mul,add_zero,mul_one,coin]
  have h := P.q_pos
  have h₀ := P.nonneg e
  field_simp

theorem coin_mem (e : E) : P.coin e ∈ Set.Ico (0:ℝ) 1 := by
  rw [← P.coins_chance ⊥ ∅]
  exact P.coins.chance_mem _ _ _

variable [Finite V] [DecidableEq E]

theorem coins_insert (he : e ∉ T) (f : Finset E → ℝ) :
    P.coins.mean ⊥ (insert e T) f = (1-P.coin e) * P.coins.mean ⊥ T f +
      P.coin e * P.coins.mean ⊥ T (fun ω => f (insert e ω)) := by
  rw [mean_insert _ _ _ _ he,P.coins_chance,P.coins_mean (⊥ ⊔ wire _)]

theorem coins_dominate (r : Setoid V) (T : Finset E) {f : Finset E → ℝ} (hf : Antitone f) :
    P.mean r T f ≤ P.coins.mean ⊥ T f := by
  induction T using Finset.induction_on generalizing r f with
  | empty => rw [mean_empty,mean_empty]
  | @insert e T he ih =>
    let g (ω : Finset E) := f (insert e ω)
    have hg : Antitone g := fun _ _ h => hf (insert_subset_insert e h)
    have h₀ := ih r hf
    have h₁ := ih (r ⊔ wire (P.ends e)) hg
    have hm : P.coins.mean ⊥ T g ≤ P.coins.mean ⊥ T f :=
      P.coins.mean_mono _ _ fun ω _ => hf (subset_insert _ _)
    rw [P.mean_insert _ _ _ he,P.coins_insert he]
    have hc := P.chance_mem r T e
    refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hc.2.le))
      (mul_le_mul_of_nonneg_left h₁ hc.1)).trans ?_
    change _ ≤ _ + P.coin e * P.coins.mean ⊥ T g
    have he' : P.coin e ≤ P.chance r T e := (P.chance_bound _ _ _).1
    linarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hm)]

end Model

end Quench.FK
end
