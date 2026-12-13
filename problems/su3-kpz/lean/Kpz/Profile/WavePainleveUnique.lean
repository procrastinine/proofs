module

public import Kpz.Profile.WavePainleveLiouville

/-!
# Uniqueness of the positive nonincreasing Painlevé II solution
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve


namespace HastingsMcLeod

variable {q v r w : ℝ → ℝ}

/-- The normalized difference is bounded, and its squared value has a
monotone weighted derivative. No Airy normalization is needed. -/
theorem unique (h : HastingsMcLeod q v) (k : HastingsMcLeod r w) : q = r := by
  let D := fun x => (q x-r x)/(q x+r x)
  let W := fun x => v x*r x-q x*w x
  let p := fun x => (q x+r x)^2
  let J := fun x => D x * W x
  have hs (x : ℝ) : 0 < q x+r x := add_pos (h.positive x) (k.positive x)
  have hp (x : ℝ) : 0 < p x ∧ p x ≤ 2*(|x|+11) :=
    ⟨pow_pos (hs x) 2, by unfold p; nlinarith only [h.growth x,k.growth x,sq_nonneg (q x-r x)]⟩
  have hb (x : ℝ) : 0 ≤ D x^2 ∧ D x^2 ≤ 1 := by
    refine ⟨sq_nonneg _,?_⟩
    unfold D
    rw [div_pow, div_le_one (pow_pos (hs x) 2)]
    nlinarith only [mul_pos (h.positive x) (k.positive x)]
  have hd (x : ℝ) : HasDerivAt D (2*W x / p x) x := by
    refine (((h.first x).sub (k.first x)).div ((h.first x).add (k.first x))
      (hs x).ne').congr_deriv ?_
    simp only [W,p,Pi.sub_apply,Pi.add_apply]
    ring
  have hw (x : ℝ) : HasDerivAt W (2*q x*r x*(q x^2-r x^2)) x := by
    refine (((h.second x).mul (k.first x)).sub
      ((h.first x).mul (k.second x))).congr_deriv ?_
    ring
  have hj (x : ℝ) : HasDerivAt J (2*W x^2/p x + 2*q x*r x*(q x-r x)^2) x := by
    refine ((hd x).mul (hw x)).congr_deriv ?_
    rw [show D x = (q x-r x)/(q x+r x) from rfl]
    have hx := hs x
    have hu := (hp x).1
    field_simp
    ring
  have hm : Monotone J := by
    intro a b hab
    apply growing hab
    intro x _
    have hu := (hp x).1
    have hx := h.positive x
    have hy := k.positive x
    exact ⟨_,hj x,by positivity⟩
  have hz := bounded_flux (f:=fun x => D x^2) hb hp (by
    intro x
    refine ((hd x).pow 2).congr_deriv ?_
    norm_num [J]
    ring) hm
  funext x
  have he := (hj x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (.of_forall hz))
  have hu := (hp x).1
  have hx := h.positive x
  have hy := k.positive x
  by_contra hne
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  exact (show 0 < 2*W x^2/p x + 2*q x*r x*(q x-r x)^2 from by positivity).ne' he

end HastingsMcLeod

end Kpz.Profile.Painleve

