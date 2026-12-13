module

public import Mbl.Heisenberg.Preparation.Slopes

/-!
# Uniform separation by a field chosen at the reference point
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

lemma pair_difference {q q' : ℂ} {x y a B : ℝ}
    (hx : ‖(x:ℂ) - (a:ℂ)*q‖ ≤ B) (hy : ‖(y:ℂ) - (a:ℂ)*q'‖ ≤ B) :
    ‖q-q'‖ * |a| ≤ |x-y| + 2*B := by
  have ht := (norm_sub_le _ _).trans (add_le_add hx hy)
  rw [sub_sub_sub_comm,← mul_sub,← Complex.ofReal_sub,norm_sub_rev] at ht
  have hu := norm_le_norm_sub_add ((a:ℂ)*(q-q')) ((x-y:ℝ):ℂ)
  rw [norm_mul,complex_norm_real,complex_norm_real] at hu
  linarith

namespace Chart

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {v x y : Sample} {m : Mesh u r}
    {P : CoreProblem u I M J} (C : P.Chart r v) (h : Size u r J)
include h

lemma pivot_reserve :
    (u^(2*corePower r))⁻¹ + 28 * increment u r ≤ u^(-(corePower r:ℤ)-2) := by
  rw [← zpow_natCast u (2*corePower r),← zpow_neg]
  have ht := h.raise (by linarith [h.big] : 28 ≤ u)
    (by have := degree_large r; omega : -(10*(corePower r:ℤ)) < -(9*(corePower r:ℤ)))
  exact h.add_le le_rfl ht (by have := degree_large r; omega) (by have := degree_large r; omega)

lemma pivot (hv : Unit J v) {s t : Config I} (hst : s ≠ t) :
    ∃ p : ↥I, ∀ x y : Sample, C.Here m x → C.Here m y →
    (u^(2*corePower r))⁻¹ * |x p-y p| ≤
      |(C.level x s - C.level x t) - (C.level y s - C.level y t)| +
        u^4 * spread ((I ∪ M).erase p.val) x y := by
  obtain ⟨p,hp⟩ := C.pivot_site h hv s t hst
  refine ⟨p,fun x y hx hy => ?_⟩
  have he := pair_difference (C.slope_error h hx hy p s) (C.slope_error h hx hy p t)
  rw [sub_sub_sub_comm (C.level x s)] at he
  have hl := (mul_le_mul_of_nonneg_right ((pivot_reserve h).trans hp)
    (abs_nonneg (x p-y p))).trans he
  have hu : 28 ≤ u^4 := (show 28 ≤ u by linarith [h.big]).trans (le_self_pow₀ h.one (by decide))
  linarith [mul_le_mul_of_nonneg_right hu (spread_nonneg ((I ∪ M).erase p.val) x y)]

end Chart

end CoreProblem

end Rotation

end Mbl.Heisenberg
