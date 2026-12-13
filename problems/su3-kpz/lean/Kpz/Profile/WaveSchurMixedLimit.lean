module

public import Kpz.Profile.WaveSchurDensityLimit

/-!
# The limiting Schur kernel at two arbitrary real parameters

The sum of the two diagonal densities controls the off-diagonal one.
Its integral is two for every mesh and for the limit. This ensures
that passage to the limit on compact sets loses no mass at infinity.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Schur

open Painleve Axis

variable (T : Tilt) {M : ℕ → Mesh}

theorem density_integral_limit (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0)) (x y : ℝ) :
    Tendsto (fun i => ∫ s, (M i).gridDensity x y s) atTop
      (𝓝 (∫ s, kernelDensity T x y s)) := by
  refine integral_under_moving_bound (kernel_integrable T x y)
    (g:=fun s => kernelDensity T x x s + kernelDensity T y y s)
    ((kernel_diagonal T x).1.add (kernel_diagonal T y).1)
    (fun i => ((M i).grid_integral x y).1)
    (H:=fun i s => (M i).gridDensity x x s + (M i).gridDensity y y s)
    (fun i => ((M i).grid_integral x x).1.add ((M i).grid_integral y y).1)
    (fun i => (M i).grid_nonneg x y) (fun i => (M i).grid_le x y)
    (mixed_density_limit T hm x y)
    (fun s => (mixed_density_limit T hm x x s).add (mixed_density_limit T hm y y s)) ?_
  rw [integral_add (kernel_diagonal T x).1 (kernel_diagonal T y).1,
    (kernel_diagonal T x).2,(kernel_diagonal T y).2]
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [integral_add ((M i).grid_integral x x).1 ((M i).grid_integral y y).1,
    (M i).grid_diagonal,(M i).grid_diagonal]

def Mesh.argument (A : Mesh) (z : ℂ) := -Complex.exp (z*A.h/2)

lemma Mesh.argument_real (A : Mesh) (x : ℝ) : A.argument x = -(exp (x*A.h/2):ℂ) := by
  simp [Mesh.argument]

/-- The finite kernel is evaluated at the negative exponential coordinates. -/
theorem kernel_limit (hm : Tendsto (fun i => (M i).h) atTop (𝓝 0)) (x y : ℝ) :
    Tendsto (fun i => ComplexKernel.M coeff (M i).L
        ((M i).argument x,(M i).argument y)) atTop
      (𝓝 (Complex.ofReal (∫ s, kernelDensity T x y s))) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (density_integral_limit T hm x y)).congr' (.of_forall fun i => ?_)
  simp only [Function.comp_apply,ComplexKernel.M,Mesh.argument_real,kernel_real,
    ((M i).grid_integral x y).2]

end Kpz.Profile.Schur
