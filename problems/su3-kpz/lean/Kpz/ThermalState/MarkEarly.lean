import Kpz.ThermalState.MarkFree

/-!
# Early separations inside the marked interval

An observation at the right edge completes the marked interval.
Earlier observations that can overlap the interval form a finite
integer interval of cardinality strictly less than its width.
A polynomial bound on each such observation gives an absolute sum
controlled by the next moment of the stationary law.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

namespace Mark

def endpoint (m : Mark) : ℤ := (right m:ℤ) + 1

/-- Coefficient with the within-interval support condition enforced. -/
def short (B : Mark → ℤ → ℂ) (m : Mark) (n : ℤ) :=
  if -(left m:ℤ) ≤ n ∧ n < endpoint m then B m n else 0

end Mark

namespace Law
variable (L : Law) {B : Mark → ℤ → ℂ} {C : ℝ} {k : ℕ}

/-- Absolute moment of the total number of marked sites. -/
def widthMoment (k : ℕ) := ∑' m, L.mark m * (Mark.width m:ℝ)^k

theorem widthMoment_zero : L.widthMoment 0 = 1 := by
  simpa [widthMoment] using L.mark_mass.tsum_eq

/-- The early part of a correlation at signed separation n. -/
def early (B : Mark → ℤ → ℂ) (n : ℤ) :=
  ∑' m, (L.mark m:ℂ) * Mark.short B m n

theorem short_finite (B : Mark → ℤ → ℂ) (m : Mark) :
    HasSum (fun n => ‖(L.mark m:ℂ) * Mark.short B m n‖)
      (∑ n ∈ Ico (-(Mark.left m:ℤ)) (Mark.endpoint m),
        ‖(L.mark m:ℂ) * Mark.short B m n‖) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [Mark.short, ite_eq_right (mt mem_Ico.mpr hn), mul_zero, norm_zero]

variable (hc : 0 ≤ C)
    (hb : ∀ m n, -(Mark.left m:ℤ) ≤ n → n < Mark.endpoint m →
       ‖B m n‖ ≤ C * (Mark.width m:ℝ)^k)

include hc hb

theorem short_bound (m : Mark) :
    (∑' n, ‖(L.mark m:ℂ) * Mark.short B m n‖) ≤
      C * (L.mark m * (Mark.width m:ℝ)^(k+1)) := by
  rw [(L.short_finite B m).tsum_eq]
  let I := Ico (-(Mark.left m:ℤ)) (Mark.endpoint m)
  have hi : (I.card:ℝ) ≤ (Mark.width m:ℝ) := by
    norm_cast
    unfold I
    rw [Int.card_Ico]
    unfold Mark.width Mark.endpoint
    omega
  calc
    _ ≤ ∑ _ ∈ I, L.mark m * (C * (Mark.width m:ℝ)^k) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,hr⟩ := mem_Ico.mp hn
      rw [Mark.short, ite_eq_left ⟨hl,hr⟩, norm_mul, Complex.norm_of_nonneg (L.mark_pos _).le]
      exact mul_le_mul_of_nonneg_left (hb m n hl hr) (L.mark_pos _).le
    _ = (I.card:ℝ) * (L.mark m * (C * (Mark.width m:ℝ)^k)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hi
      (mul_nonneg (L.mark_pos m).le (mul_nonneg hc (by positivity)))).trans_eq (by rw [pow_succ];ring)

theorem short_pairs :
    Summable (Function.uncurry (fun m n => ‖(L.mark m:ℂ) * Mark.short B m n‖)) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨fun m => (L.short_finite B m).summable,
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (L.short_bound hc hb) ((L.mark_moment (k+1)).mul_left C)⟩

theorem early_bound : Summable (fun n => ‖L.early B n‖) ∧
    ∑' n, ‖L.early B n‖ ≤ C * L.widthMoment (k+1) := by
  have h := L.short_pairs hc hb
  have h₁ (n : ℤ) : ‖L.early B n‖ ≤ ∑' m, ‖(L.mark m:ℂ) * Mark.short B m n‖ :=
    norm_tsum_le_tsum_norm (h.prod_symm.prod_factor n)
  have h₂ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h₁ h.prod_symm.prod
  refine ⟨h₂,(h₂.tsum_le_tsum h₁ h.prod_symm.prod).trans ?_⟩
  rw [h.tsum_comm,widthMoment,← tsum_mul_left]
  exact h.prod.tsum_le_tsum (L.short_bound hc hb) ((L.mark_moment (k+1)).mul_left C)

theorem early_nat_bound : Summable (fun n : ℕ => ‖L.early B n‖) ∧
    ∑' n : ℕ, ‖L.early B n‖ ≤ C * L.widthMoment (k+1) := by
  obtain ⟨hs,ht⟩ := L.early_bound hc hb
  have hi : Function.Injective (fun n : ℕ => (n:ℤ)) := by intros i j h; simpa using h
  have hu : Summable (fun n : ℕ => ‖L.early B n‖) := hs.comp_injective hi
  exact ⟨hu, (Summable.tsum_le_tsum_of_inj _ hi (fun _ _ => norm_nonneg _)
    (fun _ => le_rfl) hu hs).trans ht⟩

end Law
end Kpz.ThermalState.Block
