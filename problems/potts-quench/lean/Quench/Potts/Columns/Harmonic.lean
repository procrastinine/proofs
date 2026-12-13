module

public import Quench.Potts.Columns.Signal

/-!
# Uniform estimates for every integer harmonic
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial

open MeasureTheory Real Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {β F G : ℝ} {f g : C → ℝ} {n N j : ℕ}

theorem mode_error (hβ : 0 ≤ β) (e : ℝ) (hF : 0 ≤ F) (hf : ∀ c, |f c| ≤ F)
    (hn : 0 < n) (hr : ratio C e β n < 1) (hN : j+n ≤ N) (k : ℤ) :
    ‖timeMode e β f k j N - lineMode e β f k j‖ ≤
      2 * ratio C e β n ^ ((N-j)/n) * (F*F) := by
  rw [timeMode,lineMode,← intervalIntegral.integral_sub (mode_integrable _ _ _ _ _ _)
    (line_integrable hβ _ _ _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * ratio C e β n ^ ((N-j)/n) * (F*F)) ?_).trans_eq (by norm_num)
  intro τ hτ
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hτ
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,harmonic_norm,one_mul,Complex.norm_real,
    Real.norm_eq_abs]
  exact arc_error hβ e hF hF hf hf hn hr hN τ (Set.Ioc_subset_Icc_self hτ)

theorem mode_decay (hβ : 0 ≤ β) (e : ℝ) (hF : 0 ≤ F) (hf : ∀ c, |f c| ≤ F)
    (hc : ∑ c, f c = 0) (hn : 0 < n) (hr : ratio C e β n < 1) (k : ℤ) (j : ℕ) :
    ‖lineMode e β f k j‖ ≤ ratio C e β n ^ (j/n) * (F*F) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ratio C e β n ^ (j/n) * (F*F)) ?_).trans_eq (by norm_num)
  intro τ hτ
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hτ
  rw [norm_mul,harmonic_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht := mul_nonneg hβ hτ.1.le
  have hu := mul_nonneg hβ (sub_nonneg.mpr hτ.2)
  have he : β*τ+β*(1-τ) = β := by ring
  simpa only [he] using line_decay ht hu e hF hF hf hf hc hn (by rwa [he]) j

theorem mode_tendsto (hβ : 0 ≤ β) (e : ℝ) (f : C → ℝ) (k : ℤ) (j : ℕ) :
    Tendsto (timeMode e β f k j) atTop (𝓝 (lineMode e β f k j)) := by
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and (detect C hβ e one_pos)).exists
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun c => |f c|) univ_nonempty
  rw [tendsto_iff_dist_tendsto_zero]
  have h := exterior_vanish (ratio_nonneg C hβ e hn) hs hn j (|f a| * |f a|)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [eventually_ge_atTop (j+n)] with N hN
  rw [dist_eq_norm]
  exact mode_error hβ e (abs_nonneg _) (fun i => ha i (mem_univ _)) hn hs hN k

end Quench.Potts.Spatial
end
