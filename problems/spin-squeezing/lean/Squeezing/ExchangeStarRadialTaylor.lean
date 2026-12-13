module

public import Squeezing.ExchangeStarRadialBounds

@[expose] public section

/-!
# Radial Taylor estimates across an interval of charges
-/

noncomputable section
namespace Squeezing.ExchangeStar.Rabi
open Radial Set

private theorem first_order (f g : ℝ → ℝ) {K : ℝ}
    (hd : ∀ t, lower ≤ t → HasDerivAt f (g t) t) (hg : ∀ t, lower ≤ t → |g t| ≤ K)
    {x y : ℝ} (hx : lower ≤ x) (hy : lower ≤ y) : |f x-f y| ≤ K*|x-y| := by
  simpa only [Real.norm_eq_abs] using (convex_Ici lower).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := K) (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hg t ht) hy hx

private theorem second_order (f g j : ℝ → ℝ) {K : ℝ} (hK : 0 < K)
    (hd : ∀ t, lower ≤ t → HasDerivAt f (g t) t) (hg : ∀ t, lower ≤ t → HasDerivAt g (j t) t)
    (hj : ∀ t, lower ≤ t → |j t| ≤ K) {x y : ℝ} (hx : lower ≤ x) (hy : lower ≤ y) :
    |f x-f y-g y*(x-y)| ≤ K*(x-y)^2 := by
  have hl (v : ℝ) (hv : v ∈ uIcc 0 (x-y)) : lower ≤ v+y :=
    sub_le_iff_le_add.mp ((le_min (sub_nonpos.mpr hy) (by linarith : lower-y ≤ x-y)).trans hv.1)
  have ht : ∀ v ∈ uIcc 0 (x-y),
      HasDerivAt (fun w => f (w+y)-f y-g y*w) (g (v+y)-g y) v := by
    intro v hv
    have hh := ((hd (v+y) (hl v hv)).comp v ((hasDerivAt_id' v).add_const y)).sub_const (f y)
    simpa only [Function.comp_def,mul_one] using! hh.sub ((hasDerivAt_id' v).const_mul (g y))
  have hb (v : ℝ) (hv : v ∈ uIcc 0 (x-y)) : |g (v+y)-g y| ≤ K*|v|^1 := by
    simpa only [pow_one,add_sub_cancel_right] using first_order g j hg hj (hl v hv) hy
  simpa only [sub_add_cancel,Nat.reduceAdd,sq_abs] using step (fun w => f (w+y)-f y-g y*w)
    (fun v => g (v+y)-g y) 1 (z := x-y) hK.le (by simp) ht hb

namespace Bounded
variable {K C u x y : ℝ}

theorem F_delta (b : Bounded C K) (hu : |u| ≤ C) (hx : lower ≤ x) (hy : lower ≤ y) :
    |F₀ u (radius x) - F₀ u (radius y)| ≤ K * |x-y| :=
  first_order (fun h => F₀ u (radius h)) (fun h => F₁ u (radius h))
    (fun _ h => deriv₀_of_pos u (lower_pos h)) (fun _ => b.F₁_le hu) hx hy

theorem G_delta (b : Bounded C K) (hu : |u| ≤ C) (hx : lower ≤ x) (hy : lower ≤ y) :
    |G₀ u (radius x) - G₀ u (radius y)| ≤ K * |x-y| :=
  first_order (fun h => G₀ u (radius h)) (fun h => G₁ u (radius h))
    (fun _ => G₀_deriv u) (fun _ => b.G₁_le hu) hx hy

theorem F_taylor (b : Bounded C K) (hu : |u| ≤ C) (hx : lower ≤ x) (hy : lower ≤ y) :
    |F₀ u (radius x) - F₀ u (radius y) - F₁ u (radius y)*(x-y)| ≤ K*(x-y)^2 :=
  second_order (fun h => F₀ u (radius h)) (fun h => F₁ u (radius h)) (fun h => F₂ u (radius h))
    b.pos (fun _ h => deriv₀_of_pos u (lower_pos h)) (fun _ h => deriv₁_of_pos u (lower_pos h))
    (fun _ => b.F₂_le hu) hx hy

theorem G_taylor (b : Bounded C K) (hu : |u| ≤ C) (hx : lower ≤ x) (hy : lower ≤ y) :
    |G₀ u (radius x) - G₀ u (radius y) - G₁ u (radius y)*(x-y)| ≤ K*(x-y)^2 :=
  second_order (fun h => G₀ u (radius h)) (fun h => G₁ u (radius h)) (fun h => G₂ u (radius h))
    b.pos (fun _ => G₀_deriv u) (fun _ => G₁_deriv u) (fun _ => b.G₂_le hu) hx hy

end Bounded

end Squeezing.ExchangeStar.Rabi
