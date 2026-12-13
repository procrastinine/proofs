module

public import Squeezing.WaveQuantumSpinDerivative

@[expose] public section

/-!
# Comparing local matrix elements under a perturbation
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open WaveLocalization Filter
open scoped Topology InnerProductSpace
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] {A : Spins ι (E →L[ℂ] E)} {G : Bonds ι}
variable {s t ε K : ℝ}

variable [PseudoMetricSpace ι] [DecidableEq ι] {C d p : ℝ}
variable {x y : ℝ → E} {q r : ℝ → ι → ι → E}

structure Perturbed (A : Spins ι (E →L[ℂ] E)) (G : Bonds ι) (s p t ε : ℝ)
    (x : ℝ → E) (q : ℝ → ι → ι → E) : Prop where
  normalized : ∀ u ∈ Set.Icc 0 t, ‖x u‖ ≤ 1
  equation : ∀ u ∈ Set.Icc 0 t, HasDerivAt x (drift (generator s G A) (x u) (q u)) u
  residual : ∀ u ∈ Set.Icc 0 t, ∀ i j, ‖q u i j‖ ≤ ε*kernel p i j

/-- The input error is measured separately on each bond. Dropping
all exact interactions incident to that bond before summing makes
the cost independent of the number of sites. -/
theorem Physical.matrix_comparison (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (ht : 0 ≤ t) (he : 0 ≤ ε)
    (hx : Perturbed A G s p t ε x q) (hy : Perturbed A G s p t ε y r)
    (hd : ∀ u ∈ Set.Icc 0 t, ∀ i j, OnInputs A {i,j} (x u) (y u) (q u i j) (r u i j))
    (xs : List (ι × Axis)) :
    ‖⟪x t,product A xs (y t)⟫_ℂ -
      ⟪x 0,product (solution s G A t) xs (y 0)⟫_ℂ‖ ≤
      4*ε*Real.exp (speed K (budget C d p)*t)*xs.length*volume C d p^2*t := by
  let O (u) := product (solution s G A (t-u)) xs
  let f (u) := ⟪x u,O u (y u)⟫_ℂ
  let df (u) := I*Spin.response (O u) (x u) (y u) (q u) (r u)
  have hf (u) (hu : u ∈ Set.Icc 0 t) : HasDerivAt f (df u) u :=
    element_derivative (O:=O) (h.skew hg) (reverse_product s G A t u xs)
      (hx.equation u hu) (hy.equation u hu)
  have hp' := add_nonneg (volume_nonneg g.constant hp) (convolution_nonneg g.constant hp)
  have hs := speed_pos hk hp'
  have hm (u) (hu : u ∈ Set.Icc 0 t) : ‖df u‖ ≤
      4*ε*Real.exp (speed K (budget C d p)*t)*xs.length*volume C d p^2 := by
    rw [show df u=I*Spin.response (O u) (x u) (y u) (q u) (r u) from rfl,
      norm_mul,Complex.norm_I,one_mul]
    apply (h.response hg g hp hk hG (sub_nonneg.mpr hu.2) xs (hd u hu)
      (hx.normalized u hu) (hy.normalized u hu) he (hx.residual u hu) (hy.residual u hu)).trans
    have hu' := sub_le_self t hu.1
    change 0 < speed K (budget C d p) at hs
    gcongr
  have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=df)
    (fun u hu => (hf u hu).hasDerivWithinAt) hm (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hzero : solution s G A 0 = A := funext fun i => funext (solution_zero s G A i)
  simpa only [f,O,sub_self,hzero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] using hbound

end Spin
end Squeezing.WaveQuantum
