import Kpz.Profile.ScatterWeights
import Kpz.ThermalPressure.WeightLaw

/-!
# Uniform first and centred second differences of the width cutoff
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Set Scatter
open scoped ContDiff

lemma cutoff_differences (C : Cutoff) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, 0 < M → ∀ s : ℝ,
      |C.atScale M (s-1) - C.atScale M s| ≤ D/M ∧
      |C.atScale M (s+1) - C.atScale M s| ≤ D/M ∧
      |(C.atScale M (s-1) - C.atScale M s) + (C.atScale M (s+1) - C.atScale M s)| ≤
        D/M^2 := by
  have hc : HasCompactSupport (deriv C.c) := by
    refine HasCompactSupport.intro (isCompact_Icc (a:=1) (b:=2)) ?_
    intro x hx
    by_cases h : x < 1
    · have he : C.c =ᶠ[𝓝 x] fun _ => 1 :=
        (gt_mem_nhds h).mono fun _ hy => C.left _ (le_of_lt hy)
      rw [he.deriv_eq,deriv_const']
    have h' : 2 < x := lt_of_not_ge fun h' => hx ⟨le_of_not_gt h,h'⟩
    have he : C.c =ᶠ[𝓝 x] fun _ => 0 :=
      (lt_mem_nhds h').mono fun _ hy => C.right _ (le_of_lt hy)
    rw [he.deriv_eq,deriv_const']
  have hg : ContDiff ℝ 1 (deriv C.c) := by
    have h₂ : ContDiff ℝ (1+1) C.c := C.smooth.of_le (by norm_cast)
    exact h₂.deriv'
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨B,hB⟩ := hc.deriv.exists_bound_of_continuous (hg.continuous_deriv le_rfl)
  have hB₀ := (norm_nonneg _).trans (hB 0)
  have hf := C.smooth.differentiable (by simp)
  refine ⟨max A (2*B),le_max_of_le_right (by positivity),fun M hM s => ?_⟩
  have hstep (x : ℝ) (hx : |x-s|=1) :
      |C.atScale M x - C.atScale M s| ≤ max A (2*B)/M := by
    have h := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hf y) (fun y _ => hA y) (mem_univ (s/M)) (mem_univ (x/M))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_div, abs_div, hx, abs_of_pos hM,
      ← mul_div_assoc, mul_one] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) hM.le)
  refine ⟨hstep _ (by simp),hstep _ (by simp),?_⟩
  have hsec := secondDifference_bound (x:=s/M) (h:=1/M) (A:=0) (one_div_pos.mpr hM) hB₀
    (fun y _ => (hf y).hasDerivAt) (fun y _ => ((hg.differentiable one_ne_zero) y).hasDerivAt)
    (fun y _ => by simpa using hB y)
  rw [secondDifference,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (1/M)^2),
    div_le_iff₀ (by positivity),div_pow,one_pow, ← mul_div_assoc,mul_one] at hsec
  unfold Cutoff.atScale
  rw [sub_div,add_div,show ∀ x y z : ℝ, x-y+(z-y)=z+x-2*y by intros;ring]
  exact hsec.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Kpz.ThermalPressure
