module

public import Squeezing.GraphEnergyClippedPathSpectrum

@[expose] public section

/-!
# A transverse spin difference and its test vector

The difference of spins changes sign under the interchange of its
endpoints. A weighted spin sum acquires a correction supported on this
difference.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open scoped ComplexConjugate InnerProductSpace

namespace Path
variable {N r : ℕ} {v : Space N} {i j : Fin N} {y z : ℝ}


variable (q : Fin (r+1) ↪ Fin N) (e : Fin r)

def diff (y z : ℝ) (v : Space N) :=
  field y z (q e.castSucc) v - field y z (q e.succ) v

def sample (y z : ℝ) (a : Fin (r+1) → ℝ) (v : Space N) :=
  ∑ i, a i • field y z (q i) v

def turn (v : Space N) := permute (Equiv.swap (q e.castSucc) (q e.succ)) v

theorem diff_sub (y z : ℝ) (v w : Space N) :
    diff q e y z (v-w) = diff q e y z v - diff q e y z w := by
  simp only [diff,map_sub]
  abel

theorem diff_norm (h : y^2+z^2=1) (v : Space N) : ‖diff q e y z v‖ ≤ ‖v‖ := by
  have hf (i : Fin N) : ‖field y z i v‖ ≤ ‖v‖/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [field_norm_sq h]
    linarith
  exact (norm_sub_le _ _).trans (by linarith only [hf (q e.castSucc),hf (q e.succ)])

theorem turn_diff (y z : ℝ) (v : Space N) :
    turn q e (diff q e y z v) = -diff q e y z (turn q e v) := by
  simp only [turn,diff,map_sub,field_relabel,Equiv.swap_apply_left,Equiv.swap_apply_right,
    neg_sub]

theorem turn_field (y z : ℝ) (i : Fin (r+1)) (v : Space N) :
    turn q e (field y z (q i) v) =
      field y z (q i) (turn q e v) - gradient r e i • diff q e y z (turn q e v) := by
  have hn : e.castSucc ≠ e.succ := Fin.ne_of_val_ne (by simp)
  unfold turn diff
  rw [field_relabel]
  by_cases hi : i = e.castSucc
  · subst i
    simp [gradient,hn]
  by_cases hj : i = e.succ
  · subst i
    simp [gradient,Ne.symm hn]
  rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne hi) (q.injective.ne hj)]
  simp [gradient,hi,hj]

theorem turn_sample (y z : ℝ) (a : Fin (r+1) → ℝ) (v : Space N) :
    turn q e (sample q y z a v) = sample q y z a (turn q e v) -
      (a e.castSucc - a e.succ) • diff q e y z (turn q e v) := by
  have hm (c : ℝ) (w : Space N) : turn q e (c • w) = c • turn q e w := by
    unfold turn
    rw [←Complex.coe_smul,map_smul,Complex.coe_smul]
  have hs (w : Fin (r+1) → Space N) : turn q e (∑ i, w i) = ∑ i, turn q e (w i) := map_sum _ _ _
  simp only [sample,hs,hm,turn_field,smul_sub,smul_smul,sum_sub_distrib]
  rw [←sum_smul]
  have he : ∑ i, a i * gradient r e i = a e.castSucc-a e.succ := by
    simpa only [mul_comm] using gradient_apply e a
  rw [he]

end Path

end Squeezing.GraphEnergy.Clipped
