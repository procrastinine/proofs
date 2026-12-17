module

public import Kpz.ThermalHierarchy.Secant
import Mathlib.Analysis.Convex.Slope

/-!
# Turning on a small exchange coupling

A comparison with the two fixed perturbations of strength plus and minus
one replaces differentiability in a space of coefficients. We need only
convexity of the potential and regularity on individual temperature rays.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Kpz.ThermalHierarchy.CutPotential

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {M : E → ℝ} {C ρ A : ℝ} {e c : E}


private theorem secant_sandwich {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    f 1 - f 0 ≤ (f x - f 0)/x ∧ (f x - f 0)/x ≤ f 0 - f (-1) := by
  constructor
  · have h := hf.2 (mem_univ 0) (mem_univ 1) (sub_nonneg.mpr hx') hx.le (sub_add_cancel 1 x)
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
    rw [le_div_iff₀ hx]
    linarith
  · simpa using ConcaveOn.slope_anti_adjacent hf (mem_univ (-1)) (mem_univ x) neg_one_lt_zero hx

theorem mixture_concave (h : CutPotential M) (hC : 0 < C) {β : ℝ} (hb : 0 < β)
    (e c : E) : ConcaveOn ℝ univ (fun x : ℝ => overlap M C (x • e + c) β) := by
  have hg := ConcaveOn.smul (div_pos hC hb).le (h.line (β • c) (β • e)).neg
  refine (show (fun x : ℝ => overlap M C (x • e + c) β) = _ from ?_).symm ▸ hg
  funext x
  rw [h.overlap_eq C _ hb.ne',smul_add,smul_comm β x,add_comm]
  simp only [Pi.neg_apply,smul_eq_mul]
  ring

/-- At any fixed positive ratio of inverse temperature to coupling, the
overlap divided by the coupling has an affine limit in that ratio. -/
theorem mixing_limit (h : CutPotential M) (hC : 0 < C)
    (h₀ : ∀ s : ℝ, overlap M C (s • e + c) 0 = ρ * s)
    (h₁ : deriv (overlap M C c) 0 = -A) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℝ => overlap M C (s • e + c) (t*s)/s)
      (𝓝[>] 0) (𝓝 (ρ-A*t)) := by
  let F := fun (x s : ℝ) => overlap M C (x • e + c) (t*s)
  have ht₀ : Tendsto (fun s => t*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0)
      (hasDerivAt_id' (0:ℝ) |>.const_mul t |>.continuousAt.tendsto))
  have hF (x : ℝ) : Tendsto (F x) (𝓝[>] 0) (𝓝 (ρ*x)) := by
    rw [← h₀]
    exact ((h.overlap_analytic C _ 0 (mem_univ _)).continuousAt.tendsto).comp ht₀
  have hS : Tendsto (fun s => (F s s - F 0 s)/s) (𝓝[>] 0) (𝓝 ρ) := by
    have hl : Tendsto (fun s => F 1 s - F 0 s) (𝓝[>] 0) (𝓝 ρ) := by
      simpa using (hF 1).sub (hF 0)
    have hu : Tendsto (fun s => F 0 s - F (-1) s) (𝓝[>] 0) (𝓝 ρ) := by
      simpa using (hF 0).sub (hF (-1))
    have he : ∀ᶠ s in 𝓝[>] (0:ℝ), F 1 s - F 0 s ≤ (F s s - F 0 s)/s ∧
        (F s s - F 0 s)/s ≤ F 0 s - F (-1) s := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
        with s hs hs'
      exact secant_sandwich (h.mixture_concave hC (mul_pos ht hs) e c) hs (le_of_lt hs')
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (he.mono fun _ he => he.1) (he.mono fun _ he => he.2)
  have hz : overlap M C c 0 = 0 := by simpa using h₀ 0
  have hd : HasDerivAt (overlap M C c) (-A) (t*0) := by
    rw [mul_zero,← h₁]
    exact (h.overlap_analytic C c 0 (mem_univ _)).differentiableAt.hasDerivAt
  have hD := (hd.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul t)).tendsto_slope_zero_right
  have ht' : Tendsto (fun s => F 0 s / s) (𝓝[>] 0) (𝓝 (-A*t)) := by
    simpa only [F,Function.comp_apply, zero_add,zero_smul,mul_zero,mul_one,hz,
      sub_zero,smul_eq_mul,div_eq_inv_mul] using hD
  rw [sub_eq_add_neg,← neg_mul]
  exact (hS.add ht').congr fun s => by unfold F; ring


end Kpz.ThermalHierarchy.CutPotential
