module

public import Kpz.Profile.WavePainleveEstimate

/-!
# Stability estimates on the integration interval

Errors in an approximate solution are propagated using lower bounds
on the derivatives of quadratic functions. This keeps the constants
independent of the growing fundamental solution.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Kpz.Profile.Painleve

def window := Icc (-52:ℝ) 36

lemma start : (-52:ℝ) ∈ window := by norm_num [window]
lemma stop : (36:ℝ) ∈ window := by norm_num [window]

def Smooth (f g : ℝ → ℝ) : Prop :=
  ∀ s ∈ window, HasDerivWithinAt f (g s) window s

variable {f g h u v du dv : ℝ → ℝ} {a b c k s : ℝ}

lemma Smooth.continuous (h : Smooth f g) : ContinuousOn f window :=
  fun s hs => (h s hs).continuousWithinAt

lemma Smooth.maximum (h : Smooth f g) :
    ∃ m ∈ window, ∀ s ∈ window, |f s| ≤ |f m| :=
  isCompact_Icc.exists_isMaxOn ⟨_,start⟩ h.continuous.abs

lemma Smooth.sub (h : Smooth u du) (h' : Smooth v dv) :
    Smooth (fun x => u x - v x) (fun x => du x - dv x) :=
  fun x hx => (h x hx).sub (h' x hx)

lemma Smooth.mul (h : Smooth u du) (h' : Smooth v dv) :
    Smooth (fun x => u x * v x) (fun x => du x*v x + u x*dv x) :=
  fun x hx => (h x hx).mul (h' x hx)

lemma Smooth.times (h : Smooth u du) (k : ℝ) :
    Smooth (fun x => k*u x) (fun x => k*du x) :=
  fun x hx => (h x hx).const_mul k

lemma Smooth.rate (hf : Smooth f g) (hc : 0 ≤ c)
    (he : ∀ s ∈ window, -c ≤ g s) (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b) :
    f a ≤ f b + 88*c := by
  have hh : -c * (b-a) ≤ f b - f a := by
    apply estimate hab
    intro x hx
    have hs := Icc_subset_Icc ha.1 hb.2
    exact ⟨_,(hf x (hs hx)).mono hs,he _ (hs hx)⟩
  linarith only [hh,mul_le_mul_of_nonneg_right
    (show b-a ≤ 88 by linarith only [ha.1,hb.2]) hc]

lemma Smooth.integrate (hf : Smooth f g) (hc : 0 ≤ c)
    (he : ∀ s ∈ window, |g s| ≤ c) (ha : a ∈ window) (hb : b ∈ window) :
    |f b - f a| ≤ 88*c := by
  have ht := (convex_Icc (-52:ℝ) 36).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) hf (fun s hs => by rw [Real.norm_eq_abs];exact he _ hs) ha hb
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at ht
  rw [mul_comm (88:ℝ)]
  exact ht.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith only [ha.2,hb.1], by linarith only [ha.1,hb.2]⟩) hc)

lemma prod_bound {x z A B : ℝ} (hx : |x| ≤ A) (hz : |z| ≤ B) :
    |x*z| ≤ A*B := (abs_mul x z).le.trans (mul_le_mul hx hz (abs_nonneg _)
      ((abs_nonneg _).trans hx))

lemma sq_bound {x A : ℝ} (hx : |x| ≤ A) : x^2 ≤ A^2 :=
  by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2

lemma backward {c : ℝ} (hc : 0 ≤ c) (hf : Smooth f g) (ht : |f 36| ≤ c)
    (he : ∀ x ∈ window, ∃ a, 0 ≤ a ∧ |g x - a*f x| ≤ c)
    (hs : s ∈ window) : |f s| ≤ 180*c := by
  obtain ⟨m,hm,hm'⟩ := hf.maximum
  apply le_trans (hm' _ hs)
  have hx : 0 ≤ |f m| * c := mul_nonneg (abs_nonneg _) hc
  have hd : ∀ x ∈ window, -(2*(|f m| * c)) ≤ g x*f x + f x*g x := by
    intro x h
    obtain ⟨a,ha,ha'⟩ := he x h
    have hb := (abs_le.mp (prod_bound (hm' x h) ha')).1
    linarith only [hb,mul_nonneg ha (sq_nonneg (f x))]
  have hb := (hf.mul hf).rate (by positivity) hd hm stop hm.2
  by_contra! hbad
  have hu := mul_pos (sub_pos.mpr hbad) (show 0 < |f m| by linarith)
  have hv := mul_le_mul_of_nonneg_right hbad.le hc
  have hw : |f m|^2 = f m^2 := sq_abs _
  linarith only [hw,hu,hv,hb,sq_bound ht,hx,sq_nonneg c]

end Kpz.Profile.Painleve
