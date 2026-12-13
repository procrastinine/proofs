module

public import Quench.Potts.Columns.FieldCurvature
public import Quench.Matrices.LaplaceCurvature

/-!
# Exponential weights at a fixed site and a small real source
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial.Field

open Heat Matrix
open scoped Classical
variable {C : Type*} [Fintype C] [DecidableEq C] {n m L j : ℕ}
    {β t s : ℝ}
local notation "X" => (Fin n → C)

variable [Nonempty C] [NeZero n] {f : C → ℝ} {r D V : ℝ}

omit [NeZero n] in
theorem weight_nonneg (hβ : 0 ≤ β) (x : Fin n → Fin m → C) :
    0 ≤ pathWeight (transfer C β m) x := prod_nonneg fun _ _ => transfer_nonneg hβ _ _

theorem base (hβ : 0 ≤ β) (r : ℝ) (n : ℕ) [NeZero n] (f : C → ℝ)
    (h : ∀ i, t*r*f i ≤ D) :
    P β r n f t ≤ Real.exp D * Z₀ C β n := by
  have hl := approx_limit β 0 (0 : Fin n) f
  rw [Z_zero] at hl
  refine le_of_tendsto_of_tendsto (approx_limit β (t*r) (0 : Fin n) f)
    (hl.const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  simp only [laplace hβ,zero_mul,Real.exp_zero,mul_one,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_comm (Real.exp D)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (weight_nonneg hβ x)
  rw [columnMean,← mul_intervalMean]
  exact (intervalMean_mono fun i => h (x 0 i)).trans_eq (intervalMean_const D)

theorem small (hβ : 0 < β) (hf : ∑ i, f i = 0) (hV : 0 ≤ V)
    (hv : Z₀ C β n * (timeMode (bulkEnergy C) β f 0 0 n).re * r^2 < V)
    (ht : |t| ≤ s/2) (hp : P β r n f s ≤ D) (hm : P β r n f (-s) ≤ D) :
    P β r n f t ≤ Z₀ C β n + |t| * (8*V + (D+D)) := by
  rw [← P_zero β r n f]
  refine Laplace.limit_small_field (first β r n f) (second hβ hf r n) hv hV
    (I := fun m => Fin n → Fin m → C) (fun m x => pathWeight (transfer C β m) x)
    (fun _ x => r * columnMean f (x 0)) (fun _ => weight_nonneg hβ.le) ?_ ht hp hm
  intro u
  refine (approx_limit β (u*r) (0 : Fin n) f).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  simp only [laplace hβ.le,Laplace.value,mul_assoc]

end Quench.Potts.Spatial.Field
end
