import Kpz.ThermalTransport.Extension

/-!
# Uniform tail estimate for a fixed sweep

The error after tracing the register at the k-th fresh site is bounded
by the untraced residual at that site plus a tail of the same series.
The bound is uniform in both the full length of the sweep and the
size of the surrounding interval.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d n m N k : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}

/-- Tail bound expressed directly in the nonscalar register errors
of the free sweeps. -/
def extensionTail (η : Bond d) (β : ℝ) (R : Gate α d) (A : Joint α d (m+1)) (k : ℕ) :=
  (2 * localityFactor η (β/2) + 1) * correctionBound η (β/2)^4 *
    (∑' j, raw η β R A (j+k)) + correctionBound η (β/2)^4 * raw η β R A k

namespace Fresh

variable (h : Fresh η β R) (A : Joint α d (m+1))
include h

theorem tail_limit : Tendsto (extensionTail η β R A) atTop (𝓝 0) := by
  have h₁ := tendsto_sum_nat_add (raw η β R A)
  have h₂ := (h.raw_summable A).tendsto_atTop_zero
  unfold extensionTail
  simpa only [mul_zero,add_zero] using
    (h₁.const_mul ((2 * localityFactor η (β/2) + 1) * correctionBound η (β/2)^4)).add
      (h₂.const_mul (correctionBound η (β/2)^4))

theorem telescoping (hn : N + (m+1) ≤ n+1) (hk : k ≤ N) :
    thermal η β (stage R A n N N - stage R A n N k) ≤
      (2 * localityFactor η (β/2) + 1) * correctionBound η (β/2)^4 *
      ∑' j, raw η β R A (j+k) := by
  let f (j : ℕ) := stage R A n N (j+k)
  let L := (2 * localityFactor η (β/2) + 1) * correctionBound η (β/2)^4
  have hl : 0 ≤ L := by
    have := localityFactor_pos η (β/2)
    unfold L
    positivity
  have he := Finset.sum_range_sub f (N-k)
  simp only [f,Nat.sub_add_cancel hk,zero_add] at he
  rw [← he]
  refine (thermal_sum _ _ _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (N-k), L * raw η β R A (j+k) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show j+1+k = j+k+1 by omega]
      exact stage_increment η β R A hn (by omega)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (((summable_nat_add_iff k).mpr
        (h.raw_summable A)).sum_le_tsum _ fun _ _ => raw_nonneg _ _ _ _ _) hl

theorem stage_approximation (hn : N + (m+1) ≤ n+1) (hk : k ≤ N) :
    thermal η β (extendLeft R (n+1) N A - siteHom α _ (ptrA (stage R A n N k))) ≤
      extensionTail η β R A k := by
  have he : extendLeft R (n+1) N A - siteHom α _ (ptrA (stage R A n N k)) =
      (stage R A n N N - stage R A n N k) + residual (stage R A n N k) := by
    rw [residual_eq,sub_add_sub_cancel,stage_full R A hn]
  rw [he]
  exact (thermal_add _ _ _ _).trans (add_le_add (h.telescoping A hn hk)
    (stage_residual η β R A hn hk))

end Fresh
end Kpz.ThermalTransport
