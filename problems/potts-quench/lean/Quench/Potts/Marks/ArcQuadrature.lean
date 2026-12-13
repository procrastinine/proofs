module

public import Quench.Potts.ArcIntegral

/-!
# A finite harmonic comparison in terms of a trace ratio

The cost of changing the time propagation is a logarithm times the
ratio of two slightly shorter traces to the quantum partition
function. Sampling the harmonic at mesh vertices has a separate
error linear in the frequency.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real Arc SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n M d h : ℕ} [NeZero n] [NeZero M] {l β A B : ℝ} {P : Bulk l}
  {f : C → ℝ} {S : RowSpectrum C n}

omit [Nonempty C] in
theorem timeMode_rotated (P : Bulk l) (f : C → ℝ) (k : ℤ) (M : ℕ) [NeZero M]
    (j : Fin n) :
    SpinTorus.timeMode P f k M j =
      (M:ℂ)⁻¹ * ∑ i : Fin M, harmonic k (node M i.val) * rotated P f i j := by
  simp only [SpinTorus.timeMode,rotated,node,Complex.ofReal_div,← mul_div_assoc,
    ← Finset.sum_div]

theorem Orthonormal.harmonic_error (ho : S.Orthonormal) (D : Calibrated C P)
    (hA : 0 ≤ A) (hf : ∀ c, (f c)^2 ≤ A) (e : ℝ) (j : Fin n) (k : ℤ)
    (hd : 0 < d) (hm : M ≤ n) (hβ : 0 ≤ β) (hb : |velocity l*β-M| ≤ 1)
    (hh : ∀ a b : ℕ, a+b=M → h ≤ retained d a + retained d b)
    (hB : 0 ≤ B) (hZ : ∑ a, S.both l h a ≤ B * heatSize C l n (velocity l*β)) :
    ‖Spatial.timeMode e β f k j.val n - SpinTorus.timeMode P f k M j‖ ≤
      (8 * A * cost d * B * (1+log M) + 8*π*|(k:ℝ)| * A) / M := by
  have hM := NeZero.pos M
  rw [Spatial.timeMode,timeMode_rotated]
  refine (interval_grid _ _ (fun i => 4*A*pairCost d (M-i.val) i.val*B + 8*π*|(k:ℝ)| * A/M)
    (Spatial.mode_integrable _ _ _ _ _ _) (fun i τ =>
      ho.harmonic_cell D hA hf e i j k hd hm hβ hb hh hZ)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_sum M d) (by positivity : 0 ≤ 4*A)) hB).trans_eq (by ring)

end Quench.Potts.RowSpectrum
