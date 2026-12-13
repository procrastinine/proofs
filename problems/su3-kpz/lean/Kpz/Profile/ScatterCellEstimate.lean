import Kpz.Profile.ScatterCellDomain

/-!
# The cost of moving the endpoint of a rounded cell

Both the mesh and the displacement of the nearest grid point are
bounded by h. A derivative bound on the compact coordinates controls
them at the same time as the oscillation of the second derivative in
the centered difference.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Kpz.Profile.Scatter.Cell

variable {f : Point → ℝ} {B z y h x : ℝ} {θ : Direction}

def difference (f : Point → ℝ) (z h : ℝ) (θ : Direction) :=
  secondDifference (fun x => f (x, z, h, θ)) z h

def limitValue (f : Point → ℝ) (y : ℝ) (θ : Direction) := dx (dx f) (y, y, 0, θ)

lemma fiber_distance (hh : 0 ≤ h) (hz : |z - y| ≤ h) (hx : x ∈ Icc (z - h) (z + h))
    (θ : Direction) : ‖(x, z, h, θ) - (y, y, (0 : ℝ), θ)‖ ≤ 2 * h := by
  have he : (x, z, h, θ) - (y, y, (0 : ℝ), θ) = (x - y, z - y, h, (0 : Direction)) := by
    simp [Prod.mk_sub_mk]
  rw [he, Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_zero,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh]
  refine max_le (abs_le.mpr ?_) (max_le (hz.trans (by linarith)) (max_le (by linarith) (by linarith)))
  obtain ⟨_, _⟩ := abs_le.mp hz
  constructor <;> linarith [hx.1, hx.2]

namespace Bounds

variable (b : Bounds f B)

include b

lemma lipschitz (hθ : θ ∈ directions) {p q : Point}
    (hp : p ∈ region {θ}) (hq : q ∈ region {θ}) :
    |dx (dx f) p - dx (dx f) q| ≤ B * ‖p - q‖ := by
  rw [← Real.norm_eq_abs]
  refine (convex_fiber θ).norm_image_sub_le_of_norm_fderiv_le ?_
    (fun x hx => b.derivative x (fiber_subset hθ hx)) hq hp
  intro x hx
  exact (dx_smooth (dx_smooth (b.smooth x (fiber_subset hθ hx)))).differentiableAt (by simp)

lemma limit_bound (hθ : θ ∈ directions) (hy : y ∈ Icc (1/4) 3) :
    |limitValue f y θ| ≤ B :=
  b.value _ ⟨hy, hy, ⟨le_rfl, by norm_num⟩, hθ⟩

theorem difference_error (hθ : θ ∈ directions) (hz : z ∈ Icc (1/2) (5/2))
    (hh : h ∈ Ioc 0 (1/4)) (hy : |z - y| ≤ h) :
    |difference f z h θ - limitValue f y θ| ≤ 4 * B * h := by
  have hp : 0 < h := hh.1
  have hb := b.positive
  have hr (x : ℝ) (hx : x ∈ Icc (z - h) (z + h)) : (x, z, h, θ) ∈ region {θ} :=
    ⟨⟨by linarith [hx.1, hz.1, hh.2], by linarith [hx.2, hz.2, hh.2]⟩,
     ⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨hp.le, hh.2⟩, rfl⟩
  have hy' : y ∈ Icc (1/4) 3 := by
    obtain ⟨_, _⟩ := abs_le.mp hy
    constructor <;> linarith [hz.1, hz.2, hh.2]
  have hu : (y, y, (0 : ℝ), θ) ∈ region {θ} := ⟨hy', hy', ⟨le_rfl, by norm_num⟩, rfl⟩
  rw [show 4 * B * h = 2 * (B * (2 * h)) by ring]
  refine secondDifference_bound (g := fun x => dx f (x, z, h, θ))
    (k := fun x => dx (dx f) (x, z, h, θ)) hp (by positivity)
    (fun x hx => hasDerivAt_slice (b.smooth _ (fiber_subset hθ (hr x hx))))
    (fun x hx => hasDerivAt_slice (dx_smooth (b.smooth _ (fiber_subset hθ (hr x hx))))) ?_
  intro x hx
  exact (b.lipschitz hθ (hr x hx) hu).trans
    (mul_le_mul_of_nonneg_left (fiber_distance hp.le hy hx θ) (by linarith))

theorem difference_bound (hθ : θ ∈ directions) (hz : z ∈ Icc (1/2) (5/2))
    (hh : h ∈ Ioc 0 (1/4)) : |difference f z h θ| ≤ 2 * B := by
  have e := b.difference_error hθ hz hh (show |z - z| ≤ h by simp [hh.1.le])
  have g := b.limit_bound hθ (show z ∈ Icc (1/4) 3 from
    ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have h₀ := abs_sub_abs_le_abs_sub (difference f z h θ) (limitValue f z θ)
  nlinarith [b.positive, hh.2]

end Bounds

end Kpz.Profile.Scatter.Cell
