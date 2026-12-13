module

public import Quench.Three.Dilation.Kernel
public import Quench.Three.Dilation.Poles
public import Quench.Three.Dilation.Rigid

/-!
# Recovery of the vacuum coefficient from the exchange law

Taking both temperatures to positive infinity selects the lowest
frequency in a translation component. The normalized limit commutes
with Gaussian convolution and with the finite difference polynomial.
The growth and the comparison in the first charged family then force
the vacuum coefficient to be constant.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open MeasureTheory Complex Filter Topology FourPhase
open scoped Real

theorem smooth_tendsto {F : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hc : ∀ᶠ y in atTop, Continuous (F y))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in atTop, ∀ t, ‖F y t‖ ≤ C * weight t)
    (he : ∀ t, Tendsto (fun y => F y t) atTop (𝓝 (g t))) (n : ℕ) (r : ℂ) :
    Tendsto (fun y => smooth n (F y) r) atTop (𝓝 (smooth n g r)) := by
  obtain ⟨C,_,hC⟩ := hb
  unfold smooth
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((weight_integrable n r).const_mul C) ?_
  · filter_upwards [hc] with y hy
    unfold gaussian
    fun_prop
  · filter_upwards [hC] with y hy
    filter_upwards with t
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hy t) (norm_nonneg _)
  filter_upwards with t
  exact (he t).mul_const _

theorem shifts_tendsto {F : ℝ → ℂ → ℂ} {g : ℂ → ℂ} {c : ℝ → ℂ}
    (he : ∀ r, Tendsto (fun y => c y * F y r) atTop (𝓝 (g r)))
    (bs : List ℝ) (r : ℂ) :
    Tendsto (fun y => c y * shifts bs (F y) r) atTop (𝓝 (shifts bs g r)) := by
  induction bs generalizing r with
  | nil => exact he r
  | cons b bs ih =>
    have hl := (ih (r-π/2*I)).sub ((ih r).const_mul (phase b))
    refine hl.congr fun y => ?_
    rw [shifts_cons,shift,mul_sub,mul_left_comm (c y) (exp _)]
    rfl

def prefactor (i : Index) (y : ℝ) : ℂ := ↑(Real.exp (4*π*Modular.rho i*y))

structure Leading (H : Kernel) (i : Index) (g : ℝ → ℂ) : Prop where
  growth : RealGrowth g
  bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
    ∀ t, ‖prefactor i y * H.part i t y y‖ ≤ C * weight t
  limit (t : ℝ) : Tendsto (fun y : ℝ => prefactor i y * H.part i t y y) atTop (𝓝 (g t))

theorem Leading.annihilate {H : Kernel} {i : Index} {g : ℝ → ℂ} (h : Leading H i g)
    {bs : List ℝ} (n : ℕ)
    (ha : ∀ z : Temp, shifts bs (fun r => (H.equations n).part i r z z) = 0) :
    shifts bs (smooth n g) = 0 := by
  let F (y : ℝ) := smooth n (fun t => H.part i t y y)
  have he (r : ℂ) : Tendsto (fun y => prefactor i y * F y r) atTop (𝓝 (smooth n g r)) := by
    refine (smooth_tendsto (F := fun y t => prefactor i y * H.part i t y y) ?_
      h.bound h.limit n r).congr fun y => smooth_const_mul _ _ _ _
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    let z : Temp := ⟨y,hy⟩
    exact continuous_const.mul (H.growth i z z).1
  funext r
  apply tendsto_nhds_unique (shifts_tendsto he bs r)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hh : shifts bs (F y) = 0 := ha ⟨y,hy⟩
  simp [hh]

theorem Kernel.vacuum_constant {H : Kernel} {g f : ℝ → ℂ}
    (hg : Leading H 0 g) (hf : Leading H 2 f)
    (hr : ∀ t : ℝ, g t = ↑(g t).re ∧ f t = ↑(f t).re ∧
      0 ≤ (g t).re ∧ (g t).re ≤ (f t).re) (r : ℝ) : g r = g 0 :=
  real_rigid hg.growth hf.growth (fun n => hg.annihilate n fun z => (H.equations n).vacuum z z)
    (fun n => hf.annihilate n fun z => (H.equations n).charged z z) hr r

end Quench.Potts.Three.Magnetic.Dilation
