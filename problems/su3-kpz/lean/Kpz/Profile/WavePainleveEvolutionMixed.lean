module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Commuting the two coordinate derivatives

We use joint smoothness of sections in two real coordinates so that
differentiation in the auxiliary variable commutes with the time
derivative and twice with the spatial derivative.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Kpz.Profile.Painleve.Evolution

def RegularAt (f : ℝ → ℝ → ℝ) (u v : ℝ) :=
  ContDiffAt ℝ ∞ (Function.uncurry f) (u,v)

def d₁ (f : ℝ → ℝ → ℝ) (u v : ℝ) := deriv (fun z => f z v) u

def d₂ (f : ℝ → ℝ → ℝ) (u v : ℝ) := deriv (f u) v

namespace RegularAt

variable {f : ℝ → ℝ → ℝ} {u v : ℝ} (hf : RegularAt f u v)

private lemma left_derivative
    (h : DifferentiableAt ℝ (Function.uncurry f) (u,v)) :
    HasDerivAt (fun z => f z v)
      (fderiv ℝ (Function.uncurry f) (u,v) (1,0)) u :=
  h.hasFDerivAt.comp_hasDerivAt (l:=Function.uncurry f)
    (l':=fderiv ℝ (Function.uncurry f) (u,v)) u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u v))

private lemma right_derivative
    (h : DifferentiableAt ℝ (Function.uncurry f) (u,v)) :
    HasDerivAt (f u)
      (fderiv ℝ (Function.uncurry f) (u,v) (0,1)) v :=
  h.hasFDerivAt.comp_hasDerivAt (l:=Function.uncurry f)
    (l':=fderiv ℝ (Function.uncurry f) (u,v)) v ((hasDerivAt_const v u).prodMk (hasDerivAt_id' v))

include hf

lemma along_right : HasDerivAt (f u) (d₂ f u v) v :=
  (right_derivative (ContDiffAt.differentiableAt hf (by simp))).differentiableAt.hasDerivAt

lemma along_left : HasDerivAt (fun z => f z v) (d₁ f u v) u :=
  (left_derivative (ContDiffAt.differentiableAt hf (by simp))).differentiableAt.hasDerivAt

private lemma smooth_gradient :
    ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry f)) (u,v) :=
  ContDiffAt.fderiv_right hf (by simp)

private lemma differentiable_near :
    ∀ᶠ w in 𝓝 (u,v), DifferentiableAt ℝ (Function.uncurry f) w :=
  ((ContDiffAt.of_le hf (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono
    (fun _ h => h.differentiableAt one_ne_zero)

lemma left : RegularAt (d₁ f) u v := by
  apply ((smooth_gradient hf).clm_apply (contDiffAt_const (c:=(1,0)))).congr_of_eventuallyEq
  filter_upwards [differentiable_near hf] with w hw using (left_derivative hw).deriv

lemma right : RegularAt (d₂ f) u v := by
  apply ((smooth_gradient hf).clm_apply (contDiffAt_const (c:=(0,1)))).congr_of_eventuallyEq
  filter_upwards [differentiable_near hf] with w hw using (right_derivative hw).deriv

theorem commute : d₁ (d₂ f) u v = d₂ (d₁ f) u v := by
  let G := fderiv ℝ (Function.uncurry f)
  have hG : HasFDerivAt G (fderiv ℝ G (u,v)) (u,v) :=
    ((smooth_gradient hf).differentiableAt (by simp)).hasFDerivAt
  have ha := hG.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u v))
  have hb := hG.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id' v))
  have ha' : HasDerivAt (fun z => d₂ f z v) (fderiv ℝ G (u,v) (1,0) (0,1)) u := by
    refine ((ha.clm_apply (hasDerivAt_const u (0,1))).congr_of_eventuallyEq ?_).congr_deriv
      (by simp)
    have hu : Tendsto (fun z => (z,v)) (𝓝 u) (𝓝 (u,v)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hu.eventually (differentiable_near hf)] with z hz
    exact (right_derivative hz).deriv
  have hb' : HasDerivAt (d₁ f u) (fderiv ℝ G (u,v) (0,1) (1,0)) v := by
    refine ((hb.clm_apply (hasDerivAt_const v (1,0))).congr_of_eventuallyEq ?_).congr_deriv
      (by simp)
    have hv : Tendsto (fun z => (u,z)) (𝓝 v) (𝓝 (u,v)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hv.eventually (differentiable_near hf)] with z hz
    exact (left_derivative hz).deriv
  exact ha'.deriv.trans (((ContDiffAt.isSymmSndFDerivAt hf
    (by simp [minSmoothness_of_isRCLikeNormedField])).eq (1,0) (0,1)).trans hb'.deriv.symm)

omit hf in
theorem twice (h : ∀ u v, RegularAt f u v) :
    d₁ (d₁ (d₂ (d₂ f))) = d₂ (d₂ (d₁ (d₁ f))) := by
  have he {k : ℝ → ℝ → ℝ} (hk : ∀ u v, RegularAt k u v) :
      d₁ (d₂ k) = d₂ (d₁ k) := funext fun u => funext fun v => (hk u v).commute
  rw [he (fun u v => (h u v).right),he h,
    he (fun u v => (h u v).left.right),he (fun u v => (h u v).left)]

end RegularAt

end Kpz.Profile.Painleve.Evolution
