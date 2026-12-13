module

public import Mbl.Heisenberg.Collar.Regular
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Extending factorization identities to complex coefficients

For a complex choice of the parameters, vary the common multiplier
of their imaginary parts. All parameters are real for real multipliers,
and any bond that vanishes stays zero. Analyticity along this one line
extends the identity to the original complex point.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Filter Metric
open scoped Matrix.Norms.L2Operator Topology

variable {Λ : Finset ℤ} {F : Point → Op Λ} {u : ℝ} {d i : ℤ} {x : Point}

/-- The smaller domain on which we estimate differences. -/
structure Inner (u : ℝ) (x : Point) : Prop where
  field : ‖x.z‖ ≤ u^(-128:ℤ)
  bonds : ∀ i, ‖x.bond i‖ ≤ u^(2048:ℤ)

lemma Inner.allowed (h : Inner u x) : Allowed u x :=
  ⟨h.field.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h.field) (by norm_num)),
    fun i => (h.bonds i).trans
      (le_mul_of_one_le_left ((norm_nonneg _).trans (h.bonds i)) (by norm_num))⟩

private def through (w t : ℂ) : ℂ := w.re + (w.im:ℂ) * t

private lemma through_real (w : ℂ) (t : ℝ) : star (through w t) = through w t := by
  simp [through]

private lemma through_bound {w t : ℂ} {a : ℝ} (hw : ‖w‖ ≤ a) (ht : ‖t‖ < 2) :
    ‖through w t‖ ≤ 8*a := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hx := (Complex.abs_re_le_norm _).trans hw
  have hy := (Complex.abs_im_le_norm _).trans hw
  linarith [mul_le_mul hy ht.le (norm_nonneg _) ((norm_nonneg _).trans hw),norm_nonneg w]

private def interpolate (x : Point) (t : ℂ) : Point :=
  ⟨through x.z t,fun i => through (x.bond i) t⟩

private lemma interpolate_real (x : Point) (t : ℝ) : RealPoint (interpolate x t) :=
  ⟨through_real _ _,fun _ => through_real _ _⟩

private lemma interpolate_self (x : Point) : interpolate x Complex.I = x := by
  simp [interpolate,through,Complex.re_add_im]

private lemma interpolate_path (hx : Inner u x) : Path u (ball 0 2) (interpolate x) := by
  refine ⟨isOpen_ball,?_,?_,?_⟩
  · intro t ht
    rw [mem_ball,dist_zero_right] at ht
    exact ⟨through_bound hx.field ht,fun i => through_bound (hx.bonds i) ht⟩
  · simp only [interpolate,through]
    fun_prop
  · intro i
    simp only [interpolate,through]
    fun_prop

lemma Regular.continue_zero (h : Regular u F d)
    (he : ∀ y, Allowed u y → RealPoint y → y.bond i = 0 → F y = 0)
    (hx : Inner u x) (hi : x.bond i = 0) : F x = 0 := by
  have hp := interpolate_path hx
  have ha := (h.diff hp).analyticOnNhd isOpen_ball
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun t h => Complex.ofReal_injective.ne h)
  have hz : ∃ᶠ t in 𝓝[≠] (0:ℂ), F (interpolate x t) = 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 2)))] with t ht'
    exact he _ (hp.allowed _ ht') (interpolate_real _ _) (by simp [interpolate,through,hi])
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self (by norm_num)
  have hI : Complex.I ∈ ball (0:ℂ) 2 := by simp
  simpa only [interpolate_self,Pi.zero_apply] using
    ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected h₀ hz hI

end Mbl.Heisenberg.Collar
