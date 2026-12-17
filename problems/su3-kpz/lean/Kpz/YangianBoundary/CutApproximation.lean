import Kpz.YangianBoundary.Ratio

/-!
# Restoring a finite-range interaction at one cut

The geometric error here is measured in physical sites. We reserve
one full layer for the supporting interval of each summand.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

namespace FiniteRange

variable {d n w p : ℕ} {K t : ℝ} {A B : Fin n → Obs d n}

def count (w n r : ℕ) := if n ≤ r then n else r/w-1

lemma count_le (w n r : ℕ) : count w n r ≤ n := by
  have := Nat.div_le_self r w
  unfold count
  split <;> omega

lemma count_error (n r : ℕ) (hw : 1 ≤ w) (hr : r < n) :
    (1/2:ℝ)^(w*count w n r) ≤ 2^(2*w) * (1/2)^r := by
  rw [count, ite_eq_right (by omega : ¬n ≤ r)]
  have he : r ≤ w*(r/w-1) + 2*w := by
    have h := Nat.mod_lt r hw
    have e := Nat.mod_add_div r w
    have f : w*(r/w) ≤ w*(r/w-1) + w := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1/2:ℝ)^(2*w))
  rw [← pow_add, ← mul_assoc, ← mul_pow]
  norm_num
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

def restore (w p : ℕ) (A B : Fin n → Obs d n) (t : ℝ) (r : ℕ) :=
  relative w p A B t (count w n r)

lemma restore_full (w p : ℕ) (A B : Fin n → Obs d n) (t : ℝ) :
    restore w p A B t n = relative w p A B t n := by simp [restore,count]

variable (hA : FiniteRange A w K) (hB : FiniteRange B w K)

include hA hB

theorem restore_local (hp : p ≤ n) (t : ℝ) (r : ℕ) :
    After (p-r) (restore w p A B t r) ∧ Before (p+r) (restore w p A B t r) := by
  by_cases hr : n ≤ r
  · exact ⟨fun i hi => False.elim (by omega),fun i hi => False.elim (by omega)⟩
  by_cases hz : count w n r = 0
  · rw [restore,hz,relative_initial]
    exact ⟨Avoid.one,Avoid.one⟩
  have hs : w*count w n r+w ≤ r := by
    rw [count,ite_eq_right hr] at hz ⊢
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r / w)]
    exact Nat.mul_div_le _ _
  rw [restore,relative]
  exact ⟨After.weaken (((hA.window_after p _).boltzmann _).mul
    ((hB.window_after p _).boltzmann _)) (by omega),
    Before.weaken (((hA.window_before p _).boltzmann _).mul
    ((hB.window_before p _).boltzmann _)) (by omega)⟩

variable [NeZero d] (he : Agree p w A B) (ht : |t| ≤ 1)

include he ht

theorem restore_error (r : ℕ) :
    ‖restore w p A B t r - relative w p A B t n‖ ≤ limitCost w K * (1/2)^r := by
  by_cases hr : n ≤ r
  · rw [restore,count,ite_eq_left hr,sub_self,norm_zero]
    exact mul_nonneg (zero_le_one.trans hA.large_cost) (by positivity)
  rw [norm_sub_rev]
  refine (relative_error hA hB he ht (count_le w n r)).trans ?_
  refine (mul_le_mul_of_nonneg_left (count_error _ _ hA.positive (by omega : r < n))
    (bound_pos w K).le).trans_eq ?_
  unfold limitCost
  ring

theorem restore_control (r : ℕ) :
    Controlled (limitCost w K) (relative w p A B t r) :=
  Controlled.of_inverse (zero_lt_one.trans_le hA.large_cost) (relative_inverse ..)
    (relative_bound hA hB he ht r) (relative_bound hB hA he.symm ht r)

end FiniteRange
end Kpz.ThermalState
