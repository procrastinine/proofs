import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Growth of coefficients of a formal doublet matrix

The product with a shifted copy has terms of the form
`x^r (x/(1 ± x))^k`. A scalar recursion from its determinant bounds
the coefficients by a fourth power of the factorial. This bound permits
the underlying perturbation parameters to grow with the register size.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

open Finset
namespace Doublet

def kernel (n r k : ℕ) : ℕ :=
  if 1 ≤ k ∧ r + k ≤ n then (n-r-1).choose (k-1) else 0

private theorem factorial_pair (r k : ℕ) :
    (r+1).factorial * (k+1).factorial ≤ (r+k+1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ (k+1), Nat.factorial_succ (r+k+1),
      mul_left_comm]
    exact Nat.mul_le_mul (by omega) ih

private theorem factorial_pair_lt {r k n : ℕ} (hr : r < n) (hk : k < n)
    (hrk : r + k ≤ n) : r.factorial * k.factorial ≤ (n-1).factorial := by
  cases r with
  | zero => simpa using Nat.factorial_le (show k ≤ n-1 by omega)
  | succ r =>
    cases k with
    | zero => simpa using Nat.factorial_le (show r+1 ≤ n-1 by omega)
    | succ k => exact (factorial_pair r k).trans (Nat.factorial_le (by omega))

private theorem kernel_factorial {n r k : ℕ} (hk : 1 ≤ k) (h : r+k ≤ n) :
    kernel n r k * r.factorial * k.factorial ≤ n.factorial := by
  have hkc : (n-r-1).choose (k-1) ≤ (n-r).choose k := by
    calc
      _ ≤ (n-r-1).choose (k-1) + (n-r-1).choose (k-1+1) := Nat.le_add_right _ _
      _ = _ := by rw [← Nat.choose_succ_succ', Nat.sub_add_cancel hk,
        Nat.sub_add_cancel (show 1 ≤ n-r by omega)]
  rw [kernel, ite_eq_left ⟨hk,h⟩,mul_right_comm]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkc)).trans ?_
  have hf := Nat.choose_mul_factorial_mul_factorial (show k ≤ n-r by omega)
  have hb := Nat.le_mul_of_pos_right ((n-r).choose k * k.factorial)
    (Nat.factorial_pos (n-r-k))
  rw [hf] at hb
  refine (Nat.mul_le_mul_right _ hb).trans ?_
  exact (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add
    (n-r) r)).trans (Nat.factorial_le (by omega))

def majorant (D R : ℝ) (n : ℕ) :=
  D^n * R^(n-1) * (n.factorial : ℝ)^4

private theorem majorant_pair {D R : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) {n r k : ℕ}
    (hr : r < n) (hk : k < n) :
    kernel n r k * majorant D R r * majorant D R k ≤
      D^n * R^(n-1) * ((n.factorial : ℝ) * ((n-1).factorial : ℝ)^3) := by
  have hd := zero_le_one.trans hD
  have hr₀ := zero_le_one.trans hR
  by_cases ht : 1 ≤ k ∧ r+k ≤ n
  · have hf : (kernel n r k : ℝ) * (r.factorial : ℝ) * (k.factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast kernel_factorial ht.1 ht.2
    have hg : (r.factorial : ℝ) * (k.factorial : ℝ) ≤ (n-1).factorial := by
      exact_mod_cast factorial_pair_lt hr hk ht.2
    calc
      _ = D^(r+k) * R^(r-1+(k-1)) *
          (((kernel n r k : ℝ) * (r.factorial : ℝ) * (k.factorial : ℝ)) *
            ((r.factorial : ℝ) * (k.factorial : ℝ))^3) := by
        rw [pow_add,pow_add]
        unfold majorant
        ring
      _ ≤ _ := by gcongr <;> omega
  · rw [kernel,ite_eq_right_iff.mpr (fun h => False.elim (ht h))]
    simp only [Nat.cast_zero,zero_mul]
    positivity

private theorem majorant_sum {D R : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ range n, ∑ k ∈ range n, kernel n r k * majorant D R r * majorant D R k ≤
      majorant D R n / 2 := by
  have hd := zero_le_one.trans hD
  have hr₀ := zero_le_one.trans hR
  by_cases h : n = 1
  · subst n
    simp [kernel, majorant]
    positivity
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  let A := D^n * R^(n-1) * ((n-1).factorial : ℝ)^4
  have hA : 0 ≤ A := by unfold A; positivity
  have hf : (n.factorial : ℝ) = n * ((n-1).factorial : ℝ) := by
    exact_mod_cast (show n.factorial = n * (n-1).factorial by
      cases n with
      | zero => omega
      | succ n => simp [Nat.factorial_succ])
  calc
    _ ≤ ∑ _r ∈ range n, ∑ _k ∈ range n, D^n * R^(n-1) *
        ((n.factorial : ℝ) * ((n-1).factorial : ℝ)^3) :=
      sum_le_sum fun _ hr => sum_le_sum fun _ hk =>
        majorant_pair hD hR (mem_range.mp hr) (mem_range.mp hk)
    _ = (n : ℝ)^3 * A := by
      simp only [sum_const, card_range, nsmul_eq_mul, hf]
      unfold A
      ring
    _ ≤ ((n : ℝ) / 2) * ((n : ℝ)^3 * A) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    _ = _ := by unfold majorant A; rw [hf]; ring

/-- The first coefficient is independent of the perturbations. Each
subsequent intertwining equation spends a factor of at most `R`. -/
def cost (R : ℝ) (n : ℕ) := if n = 1 then (1 : ℝ) else R

theorem growth {D R C : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hC : 2 * C ≤ D) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h₀ : a 0 ≤ 1) (h : ∀ n, 0 < n → a n ≤ C * cost R n * a (n-1) +
      ∑ r ∈ range n, ∑ k ∈ range n, kernel n r k * a r * a k) :
    ∀ n, a n ≤ majorant D R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hd := zero_le_one.trans hD
    have hr₀ := zero_le_one.trans hR
    rcases n.eq_zero_or_pos with hn|hn
    · simpa [hn,majorant] using h₀
    have hm : 0 ≤ cost R n := by unfold cost; split <;> positivity
    have he : cost R n * R^(n-1-1) = R^(n-1) := by
      by_cases hn' : n = 1
      · simp [cost,hn']
      rw [cost, ite_eq_right_iff.mpr (fun h => False.elim (hn' h)), ← pow_succ', Nat.sub_add_cancel (show 1 ≤ n-1 by omega)]
    apply (h n hn).trans
    conv_rhs => rw [← add_halves (majorant D R n)]
    apply add_le_add
    · calc
        _ ≤ D / 2 * cost R n * majorant D R (n-1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hm)
            (ih _ (by omega)) (ha _) (by positivity)
        _ = D^n * R^(n-1) * ((n-1).factorial : ℝ)^4 / 2 := by
          unfold majorant
          rw [← he, show D^n = D * D^(n-1) by
            rw [← pow_succ',Nat.sub_add_cancel hn]]
          ring
        _ ≤ _ := by
          unfold majorant
          gcongr
          omega
    · refine le_trans ?_ (majorant_sum hD hR hn)
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro k hk
      have hi := ih r (mem_range.mp hr)
      have hj := ih k (mem_range.mp hk)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hj (ha _)
        (mul_nonneg (by positivity) ((ha _).trans hi))

end Doublet
end Kpz.Yangian.Corrected
