module

public import Kpz.Profile.WavePainleveDecay

/-!
# Real form of the Baik–Rains equations

If λ = sy/2 − y³/6 and the two Lax functions are a₊ and a₋, the
coordinates here are U = exp(λ) a₊ and V = exp(−λ) a₋. Their product
is unchanged. The equations imply that the second coordinate never
exceeds the first, even when the exponential in its definition is large.
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve

def phase (y s : ℝ) := s*y/2 - y^3/6

structure Lax (q : ℝ → ℝ) (y : ℝ) (U V : ℝ → ℝ) : Prop where
  first : ∀ s, HasDerivAt U (y*U s/2 + q s*V s) s
  second : ∀ s, HasDerivAt V (q s*U s - y*V s/2) s
  left : ∀ s, 0 ≤ U s
  right : ∀ s, 0 ≤ V s
  growth : ∀ s, U s ≤ exp (phase y s)
  normal : Tendsto (fun s => U s*V s) atTop (𝓝 1)

namespace Lax

variable {U V q v : ℝ → ℝ} {y s : ℝ} (h : Lax q y U V)

include h

lemma product (s : ℝ) :
    HasDerivAt (fun x => U x * V x) (q s*(U s^2+V s^2)) s := by
  convert (h.first s).mul (h.second s) using 1
  ring

lemma order (hy : 0 ≤ y) :
    Monotone (fun x => U x^2 - V x^2) := by
  intro a b hab
  apply growing hab
  intro x _
  have he : HasDerivAt (fun z => U z^2 - V z^2) (y*(U x^2+V x^2)) x := by
    convert ((h.first x).pow 2).sub ((h.second x).pow 2) using 1
    simp
    ring
  exact ⟨_,he,by positivity⟩

variable (hq : HastingsMcLeod q v)

include hq

lemma ordered (hy : 0 ≤ y) (s : ℝ) : V s ≤ U s := by
  by_contra! hbad
  have hb := h.left s
  let d := V s - U s
  have hd : 0 < d := sub_pos.mpr hbad
  have hlow {x : ℝ} (hx : x ≤ s) : d ≤ V x := by
    have hle := h.order hy hx
    dsimp at hle
    by_contra! hlt
    have hh := mul_nonneg hb hd.le
    have hi := pow_lt_pow_left₀ hlt (h.right x) (by decide : 2 ≠ 0)
    dsimp [d] at hi hh
    linarith only [hi,hle,hh,sq_nonneg (U x)]
  let c := q s*d
  have hc : 0 < c := mul_pos (hq.positive s) hd
  let l := s-(U s+1)/c
  have hl : l ≤ s := sub_le_self _ (div_nonneg (by linarith) hc.le)
  have he : c*(s-l) ≤ U s-U l := by
    apply estimate hl
    intro x hx
    have hqv := mul_le_mul (hq.decreasing hx.2) (hlow hx.2) hd.le (hq.positive x).le
    exact ⟨_,(h.first x).hasDerivWithinAt,
      hqv.trans (le_add_of_nonneg_left (div_nonneg (mul_nonneg hy (h.left x)) (by norm_num)))⟩
  dsimp [l] at he
  rw [sub_sub_cancel,mul_div_cancel₀ _ hc.ne'] at he
  linarith only [he,h.left (s-(U s+1)/c)]

lemma unit (s : ℝ) : U s * V s ≤ 1 := by
  apply ge_of_tendsto h.normal
  filter_upwards [eventually_ge_atTop s] with t ht
  apply growing (f := fun x => U x*V x) ht
  intro x _
  exact ⟨_,h.product _,mul_nonneg (hq.positive x).le (by positivity)⟩

lemma small (hy : 0 ≤ y) (s : ℝ) : V s ≤ 1 := by
  have hv := mul_le_mul_of_nonneg_right (h.ordered hq hy s) (h.right s)
  nlinarith only [h.unit hq s,hv]

lemma rate {l r k : ℝ} (hlr : l ≤ r) (hk : ∀ x ∈ Icc l r, k ≤ q x) :
    U l * V l ≤ U r * V r * exp (-2*k*(r-l)) := by
  let F := fun x => U x * V x * exp (-2*k*(x-l))
  have he : F l ≤ F r := by
    apply growing hlr
    intro x hx
    have hu := h.left x
    have hv := h.right x
    have he' := mul_nonneg (hq.positive x).le (sq_nonneg (U x - V x))
    have hh := mul_nonneg (sub_nonneg.mpr (hk x hx)) (mul_nonneg hu hv)
    have ha := ((((hasDerivAt_id' x).sub_const l).const_mul (-2*k)).exp)
    refine ⟨_,(h.product x).mul ha,?_⟩
    have hf : 0 ≤ q x*(U x^2 + V x^2) - 2*k*(U x*V x) := by linarith only [he',hh]
    linarith only [mul_nonneg hf (exp_pos (-2*k*(x-l))).le]
  simpa [F] using he

end Lax

end Kpz.Profile.Painleve
