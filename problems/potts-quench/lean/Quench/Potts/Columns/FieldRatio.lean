module

public import Quench.Potts.Columns.FieldTurn

/-!
# Comparison with a shorter spatial circle at the same temperature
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

variable [Nonempty C]

theorem unmarked_limit (hβ : 0 ≤ β) (hn : 0 < n) :
    Tendsto (fun m => trace (transfer C β m ^ n)) atTop (𝓝 (Z₀ C β n)) := by
  let i : Fin n := ⟨0,hn⟩
  have h := approx_limit β 0 i (fun _ : C => (0:ℝ))
  rw [Z_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  rw [approx_eq hβ]
  simp [insertion]

theorem Z_nonneg (hβ : 0 ≤ β) (s : ℝ) (i : Fin n) (f : C → ℝ) :
    0 ≤ Z β s i f := by
  refine ge_of_tendsto (approx_limit β s i f) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  rw [approx_eq hβ]
  exact ((gram hβ m).pow n).pair_nonneg (Gram.gram_diagonal _ fun _ => (Real.exp_pos _).le)

theorem shorten (hβ : 0 ≤ β) (s : ℝ) (i : Fin L) (a : Fin j) (f : C → ℝ) (hj : j ≤ L) :
    Z β s i f * Z₀ C β (2*j) ≤ Z β s a f * Z₀ C β j * Z₀ C β L := by
  have hj' : 0 < j := (Nat.zero_le _).trans_lt a.isLt
  apply le_of_tendsto_of_tendsto
    ((approx_limit β s i f).mul (unmarked_limit hβ (show 0 < 2*j by omega)))
    (((approx_limit β s a f).mul (unmarked_limit hβ hj')).mul
      (unmarked_limit hβ (hj'.trans_le hj)))
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  simp only [approx_eq hβ]
  exact (gram hβ m).shorten_ratio
    (Gram.gram_diagonal _ fun _ => (Real.exp_pos _).le) hj

end Quench.Potts.Spatial.Field
end
