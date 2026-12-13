module

public import Quench.Network.Explore
public import Quench.FK.PartitionCov

/-!
# Comparison of boundary covariances with suppressed connectivity
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable {S : Slices P} [Finite V] [DecidableEq E]


variable {B : Finset ℕ}

/-- All cuts lie strictly after a and no later than b. -/
def Across (S : Slices P) (B : Finset ℕ) (a b : V) := ∀ j ∈ B, S.row a < j ∧ j ≤ S.row b

theorem loss (a b : V × V) (h₁ : S.Across B a.1 b.1) (h₂ : S.Across B a.2 b.2) :
    P.prob (⊥ ⊔ wire a) T b - P.prob ⊥ T b ≤
      S.survival B ∅ T * P.prob (⊥ ⊔ wire a) T (b.1,a.1) := by
  apply explore (fun j hj => (h₁ j hj).1) (fun j hj => (h₁ j hj).2)
    (fun j hj => (h₂ j hj).2) (Rooted.merge ⊥ a) (by simp)
  exact fun j hj _ => (left_bot S j).wire (h₁ _ hj).1.le (h₂ _ hj).1.le

theorem connectivity (hq : 2 ≤ P.q) (a b : V × V)
    (h₁ : S.Across B a.1 b.1) (h₂ : S.Across B a.2 b.2) :
    P.cov ⊥ T (P.connect ⊥ a) (P.connect ⊥ b) ≤
      S.survival B ∅ T * (P.prob ⊥ T (a.1,b.1) + P.prob ⊥ T (a.2,b.1)) := by
  have he := mul_le_mul_of_nonneg_left (loss (T := T) a b h₁ h₂) (P.factor_pos ⊥ T a).le
  rw [mul_left_comm, P.merge_gain] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (P.merge_reach_bound ⊥ T hq a b.1)
    (S.survival_nonneg _ _ _))
  have hj := P.mean_nonneg ⊥ T (fun ω _ => joinGain_nonneg (⊥ ⊔ links P.ends ω) a b)
  rw [P.prob_symm _ _ a.1,P.prob_symm _ _ a.2]
  exact (mul_le_mul_iff_right₀ (show 0 < P.q-1 by linarith)).mp
    ((le_add_of_nonneg_right hj).trans (hh.trans_eq (by ring)))

theorem cov_reach {I J : Type*} [Fintype I] [Fintype J] (hq : 2 ≤ P.q)
    (X : I → V) (Y : J → V) (hc : ∀ i j, S.Across B (X i) (Y j)) :
    P.cov ⊥ T (P.reach ⊥ X X) (P.reach ⊥ Y Y) ≤
      S.survival B ∅ T * (2 * Fintype.card I * Fintype.card J * P.mean ⊥ T (P.reach ⊥ X Y)) := by
  rw [P.mean_reach]
  unfold Model.reach
  simp only [Model.cov_sum]
  simp only [Model.cov_sum_right]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    sum_le_sum fun l _ => connectivity hq (X i,X j) (Y k,Y l) (hc _ _) (hc _ _)).trans_eq ?_
  simp only [← mul_sum]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

end Quench.FK.Slices
end
