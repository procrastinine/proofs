module

public import Kpz.Profile.WavePainleveUnique
public import Kpz.Profile.WavePainlevePair
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The left boundary condition fixes the Wronskian of two Lax pairs
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve


lemma flat {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (s t : ℝ) : f s = f t := by
  suffices a : ∀ x y, x ≤ y → f x = f y by
    exact (le_total s t).elim (a s t) (fun he => (a t s he).symm)
  intro x y hxy
  exact (growing hxy fun z _ => ⟨_,h z,le_rfl⟩).antisymm
    (falling hxy fun z _ => ⟨_,h z,le_rfl⟩)

namespace Lax

variable {U V S T q v : ℝ → ℝ} {y : ℝ} (h : Lax q y U V) (k : Lax q y S T)
  (hq : HastingsMcLeod q v)

include h hq

lemma sum_pos (s : ℝ) : 0 < U s + V s := by
  by_contra! hbad
  let c := |y|/2+q s
  let f := fun x => exp (-c*x)*(U x+V x)
  obtain ⟨x,hx,hy⟩ := ((eventually_ge_atTop s).and
    (h.normal.eventually_const_lt zero_lt_one)).exists
  have hf : f x ≤ f s := by
    apply falling hx
    intro z hz
    have hd := (((hasDerivAt_id' z).const_mul (-c)).exp).mul
      ((h.first z).add (h.second z))
    refine ⟨_,hd,?_⟩
    simp only [Pi.add_apply, mul_one]
    have he : y/2+q z ≤ c := by unfold c; linarith only [le_abs_self y,hq.decreasing hz.1]
    have hg : -y/2+q z ≤ c := by unfold c; linarith only [neg_le_abs y,hq.decreasing hz.1]
    have hu := mul_le_mul_of_nonneg_right he (h.left z)
    have hv := mul_le_mul_of_nonneg_right hg (h.right z)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hv) (exp_pos (-c*z)).le]
  have hp : 0 < U x := pos_of_mul_pos_left hy (h.right x)
  exact (mul_pos (exp_pos (-c*x)) (add_pos_of_pos_of_nonneg hp (h.right x))).not_ge
    (hf.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hbad))

lemma product_pos (s : ℝ) : 0 < U s * V s := by
  by_contra! h₀
  have hm : IsLocalMin (fun x => U x*V x) s :=
    .of_forall (fun x => h₀.trans (mul_nonneg (h.left x) (h.right x)))
  have hp : 0 < U s^2+V s^2 := by nlinarith only [h.sum_pos hq s,sq_nonneg (U s-V s)]
  exact (mul_pos (hq.positive s) hp).ne' (hm.hasDerivAt_eq_zero (h.product s))

include k

theorem determinant (s : ℝ) : U s*T s - V s*S s = 0 := by
  let W := fun x => U x*T x - V x*S x
  have hw (x : ℝ) : HasDerivAt W 0 x := by
    refine (((h.first x).mul (k.second x)).sub
      ((h.second x).mul (k.first x))).congr_deriv ?_
    ring
  let c := |W s|
  suffices c ≤ 0 from abs_nonpos_iff.mp this
  by_contra! hc
  let a := -8-3/c
  have ha : a ≤ -8 := sub_le_self _ (by positivity)
  have he : c*(-8-a) ≤ (U (-8)*V (-8)+S (-8)*T (-8))-(U a*V a+S a*T a) := by
    apply estimate (f:=fun x => U x*V x+S x*T x) ha
    intro z hz
    refine ⟨_,((h.product z).add (k.product z)).hasDerivWithinAt,?_⟩
    unfold c
    rw [flat hw s z]
    have hb : |W z| ≤ U z^2+V z^2+(S z^2+T z^2) := by
      rw [abs_le]
      unfold W
      constructor <;> nlinarith only [sq_nonneg (U z-T z),sq_nonneg (U z+T z),
        sq_nonneg (V z-S z),sq_nonneg (V z+S z)]
    rw [← mul_add]
    exact hb.trans (le_mul_of_one_le_left (by positivity) (hq.left hz.2))
  have hi : c*(-8-a) = 3 := by unfold a; rw [sub_sub_cancel,mul_div_cancel₀ _ hc.ne']
  linarith only [hi,he,h.unit hq (-8),k.unit hq (-8),h.product_pos hq a,k.product_pos hq a]

end Lax

end Kpz.Profile.Painleve

