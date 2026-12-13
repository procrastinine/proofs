module

public import Squeezing.GraphEnergyClippedPathDiff

@[expose] public section

/-!
# The odd test for a single bond

Removing half the discrete gradient of a test function makes the
corresponding weighted spin sum invariant under the bond exchange.
Pairing with a spin difference leaves only the singlet component of the
state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


variable (q : Fin (r+1) ↪ Fin N) (e : Fin r)

theorem real_part (x y : Space N) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
  exact sum_congr rfl fun _ _ => real_inner_eq_re_inner ℂ _ _

theorem field_pair (y z : ℝ) (i j : Fin N) (v w : Space N) :
    ⟪field y z i v,field y z j w⟫_ℝ = ⟪field y z i w,field y z j v⟫_ℝ := by
  have hf (k : Fin N) := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (field_star y z k)
  conv => rhs; rw [real_inner_comm]
  rw [real_part,real_part,(hf _).apply_clm,
    (hf _).apply_clm,←mul_apply_eq_comp,←mul_apply_eq_comp,(fields_commute y z i j).eq]

theorem diff_pair (y z : ℝ) (a : Fin (r+1) → ℝ) (v w : Space N) :
    ⟪diff q e y z v,sample q y z a w⟫_ℝ =
      ⟪diff q e y z w,sample q y z a v⟫_ℝ := by
  simp only [sample,inner_sum,real_inner_smul_right,diff,inner_sub_left]
  apply sum_congr rfl
  intro i _
  rw [field_pair y z _ _ v w,field_pair y z (q e.succ) _ v w]

def evenSample (y z : ℝ) (a : Fin (r+1) → ℝ) (v : Space N) :=
  sample q y z a v - ((a e.castSucc-a e.succ)/2) • diff q e y z v

theorem turn_even (y z : ℝ) (a : Fin (r+1) → ℝ) (v : Space N) :
    turn q e (evenSample q e y z a v) = evenSample q e y z a (turn q e v) := by
  have hs (w x : Space N) : turn q e (w-x) = turn q e w - turn q e x := map_sub _ _ _
  have hm (c : ℝ) (w : Space N) : turn q e (c • w) = c • turn q e w := by
    unfold turn
    rw [←Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [evenSample,hs,hm,turn_sample,turn_diff,evenSample]
  module

theorem turn_cross (y z : ℝ) (a : Fin (r+1) → ℝ) (v : Space N) :
    ⟪diff q e y z (turn q e v),evenSample q e y z a v⟫_ℝ = 0 := by
  have hh (w x : Space N) : ⟪turn q e w,turn q e x⟫_ℝ = ⟪w,x⟫_ℝ := by
    rw [real_part,real_part,turn,turn,
      LinearIsometryEquiv.inner_map_map]
  have ht : turn q e (turn q e v) = v := by
    unfold turn
    rw [←permute_mul,Equiv.swap_mul_self]
    rfl
  have h₁ := hh (diff q e y z (turn q e v)) (evenSample q e y z a v)
  rw [turn_diff,ht,turn_even,inner_neg_left] at h₁
  have h₂ (w : Space N) :
      ⟪diff q e y z v,evenSample q e y z a w⟫_ℝ =
      ⟪diff q e y z w,evenSample q e y z a v⟫_ℝ := by
    rw [evenSample,evenSample,inner_sub_right,inner_sub_right,diff_pair,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm (diff q e y z v)]
  rw [h₂] at h₁
  linarith

theorem odd_test (h : y^2+z^2=1) (a : Fin (r+1) → ℝ) (v : Space N) :
    |(a e.castSucc - a e.succ) * (‖diff q e y z v‖^2 / 2) -
      ⟪diff q e y z v,sample q y z a v⟫_ℝ| ≤
    2 * Radius.separation v (q e.castSucc) (q e.succ) * ‖evenSample q e y z a v‖ := by
  have hs : 2 * Radius.separation v (q e.castSucc) (q e.succ) = ‖v-turn q e v‖ := by
    rw [Radius.separation_norm,turn]
    ring
  have he : ⟪diff q e y z (v-turn q e v),evenSample q e y z a v⟫_ℝ =
      ⟪diff q e y z v,sample q y z a v⟫_ℝ -
      (a e.castSucc - a e.succ) * (‖diff q e y z v‖^2 / 2) := by
    rw [diff_sub,inner_sub_left,turn_cross,sub_zero,evenSample,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  rw [abs_sub_comm,←he,hs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (diff_norm q e h _) (norm_nonneg _))

end Path

end Squeezing.GraphEnergy.Clipped
