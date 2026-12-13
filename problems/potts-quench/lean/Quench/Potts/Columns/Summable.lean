module

public import Quench.Potts.Columns.Reflect
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A summable envelope for the spatial Fourier series
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial

open MeasureTheory Real Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {β F G : ℝ} {f g : C → ℝ} {n N j : ℕ}

omit [Nonempty C] in
theorem summable_blocks {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hn : 0 < n) :
    Summable (fun j : ℕ => r^(j/n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hs : Summable (fun p : ℕ × Fin n => r^p.1) := by
    simpa only [mul_one] using (summable_geometric_of_lt_one hr hr').mul_of_nonneg
      (show Summable (fun _ : Fin n => (1:ℝ)) from (hasSum_fintype _).summable)
      (fun _ => pow_nonneg hr _) (fun _ => zero_le_one)
  exact (Nat.divModEquiv n).summable_iff.mpr hs

omit [Nonempty C] in
theorem summable_abs_index {a : ℕ → ℝ} (ha : Summable a) :
    Summable (fun j : ℤ => a j.natAbs) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa using ha
  simpa only [Int.natAbs_neg,Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) zero_le_one,
    Int.natAbs_one,Int.natAbs_natCast] using (summable_nat_add_iff 1).mpr ha

omit [Nonempty C] in
theorem cos_re_bound (x : ℝ) (z : ℂ) :
    ‖cos x * z.re‖ ≤ ‖z‖ := by
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
    (Complex.abs_re_le_norm _)

theorem coefficients_summable (hβ : 0 ≤ β) (e : ℝ) (hc : ∑ c, f c = 0) (p : ℝ) (k : ℤ) :
    Summable (fun j : ℤ => cos (p*j) * (lineMode e β f k j.natAbs).re) := by
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and (detect C hβ e one_pos)).exists
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun c => |f c|) univ_nonempty
  have hu := (summable_blocks (ratio_nonneg C hβ e hn) hs hn).mul_right (|f a| * |f a|)
  exact (summable_abs_index hu).of_norm_bounded fun j => (cos_re_bound _ _).trans
    (mode_decay hβ e (abs_nonneg _) (fun c => ha c (mem_univ _)) hc hn hs k _)

theorem inside_bound (hβ : 0 ≤ β) (e : ℝ) (hF : 0 ≤ F) (hf : ∀ c, |f c| ≤ F)
    (hc : ∑ c, f c = 0) (hn : 0 < n) (hr : ratio C e β n < 1)
    (hN : 2*n ≤ N) (hj : 2*j ≤ N) (k : ℤ) :
    ‖timeMode e β f k j N‖ ≤ ratio C e β n ^ (j/n) * (3*(F*F)) := by
  have h := mode_error hβ e hF hf hn hr (j := j) (N := N) (by omega) k
  have hl := mode_decay hβ e hF hf hc hn hr k j
  have hh := pow_le_pow_of_le_one (ratio_nonneg C hβ e hn) hr.le
    (show j/n ≤ (N-j)/n from Nat.div_le_div_right (by omega))
  refine (norm_le_norm_sub_add _ (lineMode e β f k j)).trans ?_
  linarith [mul_le_mul_of_nonneg_right hh (mul_self_nonneg F)]

end Quench.Potts.Spatial
end
