module

public import Mbl.Heisenberg.Thermal.Continuation
public import Mbl.Heisenberg.Thermal.Disk
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.PSeries

/-!
# Analyticity of the infinite-volume local susceptibility

The holomorphic functions in finite volume have at most linear growth
in the volume on a common disk. Their successive differences are small
on the real diameter. A half-disk estimate gives a summable bound on
the differences in a smaller complex disk, so the limit is analytic.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Filter Metric
open scoped Topology

variable {C R B : ℝ} {ω : ℤ → ℝ}

lemma analytic_limit (hR : 0 < R) (hC : 0 < C) (f : ℕ → ℂ → ℂ) (s : ℝ → ℝ)
    (h : ∀ n : ℕ,
      (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ (f n) z ∧ ‖f n z‖ ≤ C * (n+1)) ∧
      (∀ t : ℝ, |t| ≤ R → ‖f n t - (s t : ℂ)‖ ≤ C / ((n:ℝ)+1)^5)) :
    AnalyticAt ℝ s 0 := by
  let U := ball (0:ℂ) (R/8)
  let g := fun (n : ℕ) (z : ℂ) => f (n+1) z - f n z
  let u := fun n : ℕ => 3 * C / ((n:ℝ)+1)^2
  have hu : Summable u := by
    have h₀ := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    simpa only [Nat.cast_succ,mul_one_div] using
      ((summable_nat_add_iff 1).mpr h₀).mul_left (3*C)
  have hU {z : ℂ} (hz : z ∈ U) : ‖z‖ ≤ R/8 :=
    (show ‖z‖ < R/8 by simpa [U] using hz).le
  have hd (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) : DifferentiableAt ℂ (g n) z :=
    ((h (n+1)).1 z hz).1.sub ((h n).1 z hz).1
  have hg (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖g n z‖ ≤ u n := by
    refine Disk.interior_bound hR (by simp : 1 ≤ (n:ℝ)+1)
      (by positivity : 0 ≤ 3*C) (hd n) ?_ ?_ (hU hz)
    · intro w hw
      refine (norm_sub_le _ _).trans
        ((add_le_add ((h (n+1)).1 w hw).2 ((h n).1 w hw).2).trans ?_)
      rw [Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · intro x hx
      have h₁ := (h (n+1)).2 x hx
      rw [Nat.cast_succ] at h₁
      have h₂ := (h n).2 x hx
      have h₃ : C / ((n:ℝ)+1+1)^5 ≤ C / ((n:ℝ)+1)^5 := by gcongr; linarith
      rw [show g n x = (f (n+1) x - (s x : ℂ)) - (f n x - (s x : ℂ)) by
        unfold g; abel]
      refine (norm_sub_le _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hU' : IsOpen U := isOpen_ball
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) U :=
    fun z hz => ((h n).1 z (by linarith [hU hz])).1.differentiableWithinAt
  have hdiff (n : ℕ) : DifferentiableOn ℂ (g n) U := (hf (n+1)).sub (hf n)
  have hc := Complex.differentiableOn_tsum_of_summable_norm hu hdiff hU' hg
  have hsum : AnalyticAt ℂ (fun z => (∑' n, g n z) + f 0 z) (((0:ℝ):ℂ)) :=
    (hc.add (hf 0)).analyticAt (by rw [Complex.ofReal_zero]; exact ball_mem_nhds _ (by positivity))
  refine hsum.re_ofReal.congr ?_
  filter_upwards [ball_mem_nhds (0:ℝ) (by positivity : 0 < R/8)] with x hx
  have h₀ : |x| < R/8 := by simpa [Real.norm_eq_abs] using hx
  have h₁ : (x:ℂ) ∈ U := by simpa [U,Real.norm_eq_abs] using h₀
  have ht := (tendstoUniformlyOn_tsum_nat hu hg).tendsto_at h₁
  have hc' : Tendsto (fun n => f n x) atTop (𝓝 (s x : ℂ)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (h n).2 x (by linarith)) (tendsto_poly_zero C (by norm_num)))
  have he : (∑' n, g n x) = (s x:ℂ) - f 0 x := by
    refine tendsto_nhds_unique ht ((hc'.sub_const (f 0 x)).congr ?_)
    exact fun n => (Finset.sum_range_sub (fun k => f k x) n).symm
  rw [he,sub_add_cancel,Complex.ofReal_re]

theorem susceptibility_analytic (W β : ℝ) (hB : 0 ≤ B) (hω : ∀ k, |ω k| ≤ B) (i : ℤ) :
    AnalyticOnNhd ℝ (fun t : ℝ => susceptibility W (Function.update ω i t) β) Set.univ := by
  intro x _
  let ω' := Function.update ω i x
  have hb : 0 ≤ max B |x| := hB.trans (le_max_left _ _)
  have hω' (k : ℤ) : |ω' k| ≤ max B |x| := by
    unfold ω'
    by_cases hk : k = i
    · rw [hk,Function.update_self]
      exact le_max_right _ _
    rw [Function.update_of_ne hk]
    exact (hω k).trans (le_max_left _ _)
  obtain ⟨R,C,hR,hC,hs⟩ := site_approximants W β hb hω' i
  let F := fun t : ℝ => susceptibility W (Function.update ω' i (ω' i + t)) β
  have hh : AnalyticAt ℝ F 0 :=
    analytic_limit hR hC (fun n => fieldResponse (3*n+3) W ω' β i) F hs
  have hshift : AnalyticAt ℝ (fun t : ℝ => t-x) x := analyticAt_id.sub analyticAt_const
  have h₁ : AnalyticAt ℝ F (x-x) := by rw [sub_self]; exact hh
  refine (h₁.comp (f := fun t => t-x) hshift).congr ?_
  exact Eventually.of_forall fun t => by simp [F,ω',add_comm x]

end Mbl.Heisenberg.Thermal
