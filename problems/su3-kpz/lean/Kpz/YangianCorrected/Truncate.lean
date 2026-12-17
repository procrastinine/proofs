import Kpz.YangianCorrected.Gevrey
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Finite truncation of the doublet matrix

Let `D` be the constant in the coefficient estimate and `R` the size
of the perturbation parameters. Truncating at order `m` costs a factor
of at most two relative to the first term of each tail as long as
`2 D R m^4 ‖x‖ ≤ 1`. In particular the first-order bound on the matrix
is independent of `R`.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def trunc (M : ℕ → E) (m : ℕ) (x : ℂ) :=
  ∑ n ∈ range (m+1), x^n • M n

def admissible (D R : ℝ) (m : ℕ) (x : ℂ) :=
  2 * D * R * (m : ℝ)^4 * ‖x‖ ≤ 1

theorem majorant_next {D R : ℝ} {n : ℕ} (hn : 0 < n) :
    majorant D R (n+1) = D * R * ((n : ℝ)+1)^4 * majorant D R n := by
  unfold majorant
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,Nat.add_sub_cancel,pow_succ]
  rw [show R^n = R * R^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hn]]
  ring

theorem admissible.tail {D R : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) {m : ℕ} {x : ℂ}
    (h : admissible D R m x) {M : ℕ → E} (hM : ∀ j, ‖M j‖ ≤ majorant D R j)
    {k n : ℕ} (hk : 0 < k) (hn : k+n ≤ m+1) :
    ‖∑ j ∈ range n, x^(k+j) • M (k+j)‖ ≤ 2 * ‖x‖^k * majorant D R k := by
  have hd := zero_le_one.trans hD
  have hr := zero_le_one.trans hR
  have hm (j : ℕ) := (norm_nonneg _).trans (hM j)
  induction n generalizing k with
  | zero => simp only [range_zero,sum_empty,norm_zero]; exact mul_nonneg (by positivity) (hm k)
  | succ n ih =>
    rw [sum_range_succ',Nat.add_zero]
    have ha := mul_le_mul_of_nonneg_left (hM k) (pow_nonneg (norm_nonneg x) k)
    by_cases hn₀ : n = 0
    · subst n
      simp only [range_zero,sum_empty,zero_add,norm_smul,norm_pow]
      exact ha.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
        (by positivity) (by norm_num)) (hm k))
    have hj := ih (k := k+1) (by omega) (by omega)
    have he (i : ℕ) : k+1+i = k+(i+1) := by omega
    simp_rw [he] at hj
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_pow]
    refine (add_le_add hj ha).trans ?_
    have hb : 2 * D * R * ((k:ℝ)+1)^4 * ‖x‖ ≤ 1 := by
      refine le_trans ?_ h
      have hk₁ : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
      gcongr
    rw [majorant_next hk,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hb
      (mul_nonneg (pow_nonneg (norm_nonneg x) k) (hm k))]

theorem admissible.first {D R : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) {m : ℕ} {x : ℂ}
    (h : admissible D R m x) {M : ℕ → E} (hM : ∀ j, ‖M j‖ ≤ majorant D R j) :
    ‖trunc M m x - M 0‖ ≤ 2 * D * ‖x‖ := by
  have ht := h.tail hD hR hM (k:=1) (n:=m) (by decide) (by omega)
  simp only [trunc,sum_range_succ',pow_zero,one_smul,add_sub_cancel_right]
  simp only [Nat.add_comm 1,majorant,Nat.factorial_one,Nat.cast_one,pow_one,
    Nat.sub_self,pow_zero,mul_one,one_pow] at ht
  exact ht.trans_eq (by ring)

theorem admissible.second {D R : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) {m : ℕ} {x : ℂ}
    (h : admissible D R m x) {M : ℕ → E} (hM : ∀ j, ‖M j‖ ≤ majorant D R j)
    (hm : 1 ≤ m) :
    ‖trunc M m x - M 0 - x • M 1‖ ≤ 32 * D^2 * R * ‖x‖^2 := by
  rcases m with _|m
  · omega
  have ht := h.tail hD hR hM (k:=2) (n:=m) (by decide) (by omega)
  rw [trunc,sum_range_succ',pow_zero,one_smul,add_sub_cancel_right,sum_range_succ']
  change ‖(∑ j ∈ range m, x^(j+2) • M (j+2)) + x^1 • M 1 - x • M 1‖ ≤ _
  rw [pow_one, add_sub_cancel_right]
  simp only [Nat.add_comm 2] at ht
  refine ht.trans_eq ?_
  norm_num [majorant,Nat.factorial]
  ring

end Doublet
end Kpz.Yangian.Corrected
