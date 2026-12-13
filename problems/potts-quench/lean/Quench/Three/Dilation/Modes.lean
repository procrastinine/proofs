module

public import Quench.Three.Dilation.Leading
public import Quench.Three.Characters.Translation

/-!
# Thermal modes with varying amplitudes

For a single label the joint character at two temperatures is a
product of exponentials. A coefficient bounded by every positive
exponential of the energy is enough for normal convergence on each
pair of compact subsets of the right half-plane.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex Filter Topology FourPhase Quench.Potts.Three.Modular
open scoped Real

def modeAt (a : Label) (z w : ℂ) :=
  Modular.turn a.chiralL (z*I) * Modular.turn a.chiralR (w*I)

def traceOf (A : Label → ℂ) (z w : ℂ) := ∑' a, A a * modeAt a z w

def restrictTo (i : Index) (A : Label → ℂ) (a : Label) := if a.family = i then A a else 0

def Small (A : Label → ℂ) (M : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ a : Label, ‖A a‖ ≤ M x * Real.exp (x*a.rate)

theorem label_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun a : Label => Real.exp (-x*a.rate)) := by
  have ht : Summable (fun m : ℕ => Real.exp (-x*(m:ℝ))) := by
    simp_rw [mul_comm (-x),Real.exp_nat_mul]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hs : Summable (fun p : Index × ℕ × ℕ =>
      Real.exp x * (Real.exp (-x*p.2.1) * Real.exp (-x*p.2.2))) :=
    (show Summable (fun _ : Index => Real.exp x) from (hasSum_fintype _).summable).mul_of_nonneg
      (ht.mul_of_nonneg ht (fun _ => by positivity) (fun _ => by positivity))
      (fun _ => by positivity) (fun _ => by positivity)
  have hi : Function.Injective (fun a : Label => (a.family,a.left,a.right)) := by
    rintro ⟨i,m,n⟩ ⟨j,s,t⟩; simp
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hs.comp_injective hi)
  intro a
  simp only [Function.comp_apply,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left a.lower hx.le]

theorem modeAt_norm (a : Label) (z w : ℂ) :
    ‖modeAt a z w‖ = Real.exp (-(2*π)*(a.chiralL*z.re+a.chiralR*w.re)) := by
  rw [modeAt,norm_mul,turn_norm,turn_norm,← Real.exp_add,mul_I_im,mul_I_im]
  ring_nf

theorem modeAt_shift (a : Label) (z w : ℂ) :
    modeAt a (z-I) w = phases.z a.family * modeAt a z w ∧
    modeAt a z (w-I) = phases.z a.family * modeAt a z w := by
  simp only [modeAt,sub_mul,I_mul_I,sub_neg_eq_add,Label.chiralL,Label.chiralR,turn_shift]
  constructor <;> ring

theorem modeAt_real (a : Label) (y : ℝ) : modeAt a y y = Real.exp (-y*a.rate) := by
  change Modular.turn a.chiralL (axis y) * Modular.turn a.chiralR (axis y) = _
  rw [turn_axis,turn_axis,← ofReal_mul,← Real.exp_add,a.energy]
  ring_nf

theorem modeAt_tilt (a : Label) (y s : ℝ) :
    modeAt a (y*Real.exp (π*s) : ℝ) (y*Real.exp (-(π*s)) : ℝ) = Real.exp (-y*a.tilt s) := by
  change Modular.turn a.chiralL (axis _) * Modular.turn a.chiralR (axis _) = _
  rw [turn_axis,turn_axis,← ofReal_mul,← Real.exp_add,a.tilt_eq]
  ring_nf

variable {A : Label → ℂ} {M : ℝ → ℝ} {x b : ℝ} {z w : ℂ}

theorem Small.nonneg (h : Small A M) (hx : 0 < x) : 0 ≤ M x :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h x hx ⟨0,0,0⟩)) (Real.exp_pos _)

theorem Small.restrict (h : Small A M) (i : Index) : Small (restrictTo i A) M := by
  intro x hx a
  unfold restrictTo
  split
  · exact h _ hx a
  rw [norm_zero]
  exact mul_nonneg (h.nonneg hx) (Real.exp_pos _).le

theorem modeAt_bound (a : Label) (hx : 0 < x) (hz : z.re ∈ Set.Icc x b)
    (hw : w.re ∈ Set.Icc x b) :
    ‖modeAt a z w‖ ≤ Real.exp (-x*a.rate) * Real.exp (2*π*b/15) := by
  rw [modeAt_norm,← Real.exp_add,Real.exp_le_exp,a.energy]
  have h : -(b/15) ≤ a.chiralL*(z.re-x)+a.chiralR*(w.re-x) := by
    linarith [mul_le_mul_of_nonneg_right a.left_lower (sub_nonneg.mpr hz.1),
      mul_le_mul_of_nonneg_right a.right_lower (sub_nonneg.mpr hw.1),hz.2,hw.2]
  linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

theorem Small.bound (h : Small A M) (a : Label) (hx : 0 < x)
    (hz : z.re ∈ Set.Icc (2*x) b) (hw : w.re ∈ Set.Icc (2*x) b) :
    ‖A a * modeAt a z w‖ ≤ M x * (Real.exp (-x*a.rate) * Real.exp (2*π*b/15)) := by
  rw [norm_mul]
  refine (mul_le_mul (h x hx a) (modeAt_bound a (by positivity) hz hw)
    (norm_nonneg _) ((norm_nonneg _).trans (h x hx a))).trans_eq ?_
  rw [mul_assoc,← mul_assoc (Real.exp _),← Real.exp_add]
  ring_nf

theorem Small.summable (h : Small A M) (hz : 0 < z.re) (hw : 0 < w.re) :
    Summable (fun a => A a * modeAt a z w) := by
  have hx := half_pos (lt_min hz hw)
  refine (((label_summable hx).mul_right (Real.exp (2*π*max z.re w.re/15))).mul_left _).of_norm_bounded
    (fun a => h.bound a hx ⟨?_,le_max_left _ _⟩ ⟨?_,le_max_right _ _⟩)
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_le_left _ _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact min_le_right _ _

end Quench.Potts.Three.Magnetic.Dilation
