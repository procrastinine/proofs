module

public import Monitored.Strip
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# From cancellation in a boundary sum to the cubic cut estimate

The scale index is the base-two logarithm of the radius.
The input on the boundary is its passage probability multiplied
by the side length.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Winding

/-- The signed boundary comparison, with the gain per dyadic scale `q`. -/
structure Flux (H P : ℕ → ℝ) (c C K q : ℝ) : Prop where
  pos (m) : 0 ≤ H m
  bpos (m) : 0 ≤ P m
  lower (m) : c * 4^m ≤ P m ^ 3
  upper (m) : P m ^ 3 ≤ C * 4^m
  cpos : 0 < c
  Cpos : 0 < C
  Kpos : 0 < K
  decay : q ∈ Set.Ioo (0:ℝ) 1
  compare (m n) : m ≤ n → H m * P n ≤ K * q^(n-m) * (P m * H n)

def cubic (H : ℕ → ℝ) (n : ℕ) := ∑ m ∈ range (n+1), 4^(n-m) * H m ^ 3

namespace Flux

variable {H P : ℕ → ℝ} {c C K q : ℝ} (h : Flux H P c C K q)

include h

/-- Quantitative gain beyond the marginal exponent. -/
theorem term (m n : ℕ) (hm : m ≤ n) :
    4^(n-m) * H m ^ 3 ≤ (K^3 * C / c * H n ^ 3) * (q^3)^(n-m) := by
  have hk := h.Kpos
  have hq := h.decay.1
  have hh := h.pos m
  have hn := h.pos n
  have hc := h.cpos
  have he : (q^3)^(n-m) = (q^(n-m))^3 := by rw [← pow_mul,← pow_mul,mul_comm]
  apply (mul_le_mul_iff_right₀ (show 0 < c * 4^m by positivity)).mp
  calc
    _ = H m ^ 3 * (c * 4^n) := by
      conv_rhs => rw [← Nat.add_sub_of_le hm, pow_add]
      ring
    _ ≤ (H m * P n)^3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (h.lower n) (by positivity)
    _ ≤ (K * q^(n-m) * (P m * H n))^3 :=
      pow_le_pow_left₀ (mul_nonneg hh (h.bpos n)) (h.compare m n hm) _
    _ ≤ (K * q^(n-m) * H n)^3 * (C * 4^m) := by
      rw [mul_comm (P m),← mul_assoc,mul_pow _ (P m)]
      exact mul_le_mul_of_nonneg_left (h.upper m) (by positivity)
    _ = _ := by
      rw [he,div_eq_mul_inv]
      ring_nf
      simp [hc.ne']

theorem scale_sum (n : ℕ) :
    H n ^ 3 ≤ cubic H n ∧
    cubic H n ≤ K^3 * C / c * H n ^ 3 * (1 - q^3)⁻¹ := by
  have hk := h.Kpos
  have hq := h.decay.1
  have hn := h.pos n
  have hc := h.cpos
  have hC := h.Cpos
  unfold cubic
  constructor
  · have hh := single_le_sum (s := range (n+1))
      (f := fun m => (4:ℝ)^(n-m) * H m ^ 3)
      (fun m _ => mul_nonneg (by positivity) (pow_nonneg (h.pos m) _))
      (show n ∈ range (n+1) by simp)
    simpa using hh
  · calc
      _ ≤ ∑ m ∈ range (n+1), (K^3 * C / c * H n ^ 3) * (q^3)^(n-m) :=
          sum_le_sum fun m hm => h.term _ _ (Nat.le_of_lt_succ (mem_range.mp hm))
      _ = (K^3 * C / c * H n ^ 3) * ∑ m ∈ range (n+1), (q^3)^m := by
        rw [← mul_sum, ← sum_range_reflect (fun m => (q^3)^m)]
        simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq' := pow_lt_one₀ hq.le h.decay.2 (by decide : 3 ≠ 0)
        rw [← one_div,le_div_iff₀ (sub_pos.mpr hq'),geom_sum_mul_neg]
        exact sub_le_self _ (by positivity)

end Flux

end Monitored.Winding
