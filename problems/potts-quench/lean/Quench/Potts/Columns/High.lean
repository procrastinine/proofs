module

public import Quench.Potts.Columns.Summable
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The fixed-temperature Matsubara coefficients vanish at high frequency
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
theorem harmonic_tail (β : ℝ) (e : ℝ) (f : C → ℝ) (j : ℕ) :
    Tendsto (fun k : ℕ => lineMode e β f k j) atTop (𝓝 0) := by
  let g (τ : ℝ) : ℂ := line e (β*τ) (β*(1-τ)) f f j
  have ht := (Real.tendsto_integral_exp_smul_cocompact
    ((Set.Ioc (0:ℝ) 1).indicator g)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact)
  refine ht.congr fun k => ?_
  rw [Function.comp_apply,lineMode,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [Set.indicator_mul_right,Circle.smul_def,smul_eq_mul,Real.fourierChar_apply]
  congr 1
  rw [harmonic]
  push_cast
  ring_nf

theorem coefficient_tail (hβ : 0 ≤ β) (e : ℝ) (hc : ∑ c, f c = 0) (p : ℝ) :
    Tendsto (fun k : ℕ => coefficient e β f p k) atTop (𝓝 0) := by
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and (detect C hβ e one_pos)).exists
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun c => |f c|) univ_nonempty
  have hu := (summable_blocks (ratio_nonneg C hβ e hn) hs hn).mul_right (|f a| * |f a|)
  unfold coefficient
  rw [show (0:ℝ) = ∑' _j : ℤ, (0:ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence (summable_abs_index hu)
    (fun j => ?_) (Eventually.of_forall fun k j => ?_)
  · simpa using ((Complex.continuous_re.tendsto _).comp
      (harmonic_tail β e f j.natAbs)).const_mul (cos (p*j))
  exact (cos_re_bound _ _).trans (mode_decay hβ e (abs_nonneg _) (fun c => ha c (mem_univ _))
    hc hn hs k _)

end Quench.Potts.Spatial
end
