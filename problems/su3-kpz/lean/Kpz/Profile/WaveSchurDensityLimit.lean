module

public import Kpz.Profile.WaveSchurGridDensity

/-!
# Density convergence at a fixed point on the real line
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve

namespace Zoom

variable {ι : Type*} (A : Zoom ι) (T : Tilt)

lemma positive_coordinates {y : ℝ} (hy : 0 ≤ y) (s : ℝ) :
    Tendsto (fun i => (A.grid i).X (A.atSite s i) (y*(A.grid i).h/2)) A.U (𝓝 (T.X y s)) ∧
    Tendsto (fun i => (A.grid i).Y (A.atSite s i) (y*(A.grid i).h/2)) A.U (𝓝 (T.Y y s)) := by
  let B := Ray.fixed A hy
  obtain ⟨_,_,hu,hv,_⟩ := B.identify T hy
  rw [← hu,← hv]
  exact ⟨B.left_limit _ _ (A.atSite_track s),B.right_limit _ _ (A.atSite_track s)⟩

lemma signed_coordinates (y s : ℝ) :
    Tendsto (fun i => (A.grid i).X (A.atSite s i) (y*(A.grid i).h/2)) A.U
      (𝓝 (psi T y s).1) ∧
    Tendsto (fun i => (A.grid i).Y (A.atSite s i) (y*(A.grid i).h/2)) A.U
      (𝓝 (psi T y s).2) := by
  by_cases h : 0 ≤ y
  · rw [psi,ite_eq_left h]
    exact A.positive_coordinates T h s
  rw [psi,ite_eq_right h]
  obtain ⟨hu,hv⟩ := A.positive_coordinates T (neg_nonneg.mpr (le_of_not_ge h)) s
  refine ⟨hv.congr' (.of_forall fun i => ?_),hu.congr' (.of_forall fun i => ?_)⟩
  · rw [neg_mul,neg_div,((A.grid i).reflected _ _).2]
  rw [neg_mul,neg_div,((A.grid i).reflected _ _).1]

lemma V_limit (y s : ℝ) :
    Tendsto (fun i => (A.grid i).V (A.atSite s i) (y*(A.grid i).h/2)) A.U
      (𝓝 (psi T y s).2) := by
  have ht := (A.fine.const_mul y).div_const 2
  rw [mul_zero,zero_div] at ht
  have he := ((continuous_exp.tendsto (0:ℝ)).comp ht)
  rw [exp_zero] at he
  have hv := (he.inv₀ one_ne_zero).mul (A.signed_coordinates T y s).2
  rw [inv_one,one_mul] at hv
  exact hv.congr' (.of_forall fun i => ((A.grid i).V_eq _ _).symm)

theorem grid_density_limit (x y s : ℝ) :
    Tendsto (fun i => (A.grid i).gridDensity x y s) A.U (𝓝 (kernelDensity T x y s)) := by
  have hq := A.limits_q _ _ (A.atSite_track s)
  have hq' := A.limits_q _ _ (A.atSite_track s).next
  have hp := A.solution.unique T.scalar
  rw [hp] at hq hq'
  have hh := (hq.mul ((A.signed_coordinates T x s).1.mul (A.signed_coordinates T y s).1)).add
    (hq'.mul ((A.V_limit T x s).mul (A.V_limit T y s)))
  rw [kernelDensity,mul_add]
  refine hh.congr' ?_
  filter_upwards [A.room s] with i hi using ((A.grid i).grid_eq hi.le x y).symm

end Zoom

theorem mixed_density_limit (T : Tilt) {M : ℕ → Mesh}
    (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0)) (x y s : ℝ) :
    Tendsto (fun i => (M i).gridDensity x y s) atTop (𝓝 (kernelDensity T x y s)) := by
  rw [Filter.tendsto_iff_ultrafilter]
  exact fun U hu => (⟨U,M,hm.mono_left hu⟩ : Zoom ℕ).grid_density_limit T x y s

end Kpz.Profile.Schur
