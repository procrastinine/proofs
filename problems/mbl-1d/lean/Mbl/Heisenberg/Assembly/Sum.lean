module

public import Mbl.Heisenberg.Assembly.Influence

/-!
# Summing variations without a volume factor

The change of a single chosen gap is compared with the change of the
full gap. All other terms can be bounded using the twofold overlap
estimate. This bound is uniform in the number of cells.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows.System

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
  (D : w.System u mesh)

variable (σ : w.Choice) (s t : Config b.volume) (x y : Sample)

lemma total_cost {l : ℤ} (hl : l ∈ b.cells) {S T : Finset ℤ} {c : ℝ}
    (hmain : c ≤ |D.change σ s t x y l| + u^4 * variation S x y + charge b u S T x y l)
    (hrest : ∀ k ∈ b.cells, k ≠ l → w.touched σ s t k →
      |D.change σ s t x y k| ≤ charge b u S T x y k) :
    c ≤ |D.gap σ x s t - D.gap σ y s t| + 11*u^4 * variation S x y +
      4*(u^4)⁻¹ * variation T x y := by
  have hd := gap_component b.cells l hl (D.change σ s t x y)
  rw [← D.change_sum] at hd
  have he : ∑ k ∈ b.cells.erase l, |D.change σ s t x y k| ≤
      ∑ k ∈ b.cells.erase l, charge b u S T x y k := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    by_cases ht : w.touched σ s t k
    · exact hrest k hk hne ht
    · rw [D.untouched_zero σ s t x y hk ht,abs_zero]
      exact charge_nonneg _ _ _ _ _ _ _
  have hc := charge_sum b u S T x y
  rw [← add_sum_erase _ _ hl] at hc
  linarith only [hmain,hd,he,hc]

lemma scale_gap :
    Real.exp (-D.K) ≤ (u^(2*corePower r))⁻¹ := by
  have hp := D.pos
  rw [D.exp_neg_K]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ D.large.le (by omega))

lemma scale_middle :
    Real.exp (-D.K) + 4*(u^4)⁻¹ ≤ 1 := by
  have hp := D.pos
  have hp' : 0 < corePower r := by unfold corePower; positivity
  have h₁ : Real.exp (-D.K) ≤ (u^4)⁻¹ := by
    rw [D.exp_neg_K]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ D.large.le (by omega))
  have h₂ : 5*(u^4)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact (show 5 ≤ u by linarith [D.hu]).trans (le_self_pow₀ D.large.le (by decide))
  linarith only [h₁,h₂]

lemma scale_rest : 11*u^4 ≤ Real.exp D.K := by
  have hp : 0 < corePower r := by unfold corePower; positivity
  rw [D.exp_K]
  exact D.raise (by linarith [D.hu]) (by omega)

lemma from_core {A : Finset ℤ} {p : ℤ}
    (he : (u^(2*corePower r))⁻¹ * |x p-y p| ≤
      |D.gap σ x s t - D.gap σ y s t| + 11*u^4 * variation (A.erase p) x y +
        4*(u^4)⁻¹ * variation ∅ x y) :
    Real.exp (-D.K) * |x p-y p| ≤ |D.gap σ x s t - D.gap σ y s t| +
      Real.exp D.K * variation (A.erase p) x y := by
  have h₀ : variation ∅ x y = 0 := by simp [variation]
  rw [h₀,mul_zero,add_zero] at he
  exact (mul_le_mul_of_nonneg_right D.scale_gap (abs_nonneg _)).trans
    (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right D.scale_rest
      (variation_nonneg _ _ _))))

lemma from_middle {A : Finset ℤ} {p : ℤ}
    (he : |x p-y p| ≤ |D.gap σ x s t - D.gap σ y s t| +
      11*u^4 * variation (A.erase p) x y + 4*(u^4)⁻¹ * variation {p} x y) :
    Real.exp (-D.K) * |x p-y p| ≤ |D.gap σ x s t - D.gap σ y s t| +
      Real.exp D.K * variation (A.erase p) x y := by
  have h₀ : variation {p} x y = |x p-y p| := by simp [variation]
  rw [h₀] at he
  linarith only [he,mul_le_mul_of_nonneg_right D.scale_middle (abs_nonneg (x p-y p)),
    mul_le_mul_of_nonneg_right D.scale_rest (variation_nonneg (A.erase p) x y)]

end Mbl.Heisenberg.Rotation.Windows.System
