module

public import Squeezing.VelocityPath

@[expose] public section

/-!
# A quadratic bound from passivity

Passivity gives a quadratic inequality with a freely chosen rotation
angle. Varying that angle along a straight path bounds the loss
without dividing by it. A nonzero passivity error is allowed.
-/

noncomputable section
namespace Squeezing.FieldRelease

open Filter
open scoped Topology

variable {h C δ : ℝ}


theorem decreases {F G : ℝ → ℝ} (hd : ∀ s, 0 ≤ s → HasDerivAt F (G s) s)
    (hg : ∀ s, 0 ≤ s → G s ≤ 0) {s : ℝ} (hs : 0 ≤ s) : F s ≤ F 0 := by
  have hm : AntitoneOn F (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s h => (hd s h).continuousAt.continuousWithinAt)
      (fun s h => (hd s (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun s h => ((hd _ (interior_subset h)).deriv).trans_le (hg _ (interior_subset h)))
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs

theorem quadratic {F G D : ℝ → ℝ} (hf : ∀ s, HasDerivAt F (G s) s)
    (hg : ∀ s, HasDerivAt G (D s) s) (hh : ∀ s, D s ≤ C) (r : ℝ) :
    F r ≤ F 0 + r*G 0 + C*r^2/2 := by
  have hl (s : ℝ) (hs : 0 ≤ s) : G (r*s)*r - C*r^2*s ≤ G 0*r := by
    let w (s : ℝ) := G (r*s)*r - C*r^2*s
    let u (s : ℝ) := D (r*s)*r*r - C*r^2
    have hd (s : ℝ) (_ : 0 ≤ s) : HasDerivAt w (u s) s := by
      simpa only [w,u,Function.comp_def,mul_one,Pi.sub_def] using!
        (((hg (r*s)).comp s ((hasDerivAt_id' s).const_mul r)).mul_const r).sub
          ((hasDerivAt_id' s).const_mul (C*r^2))
    have hu (s : ℝ) (_ : 0 ≤ s) : u s ≤ 0 := by
      unfold u
      linear_combination r^2 * hh (r*s)
    simpa only [w,mul_zero,sub_zero] using decreases hd hu hs
  let w (s : ℝ) := F (r*s) - G 0*r*s - C*r^2/2*s^2
  let u (s : ℝ) := G (r*s)*r - G 0*r - C*r^2/2*(2*s)
  have hd (s : ℝ) (_ : 0 ≤ s) : HasDerivAt w (u s) s := by
    simpa only [w,u,Function.comp_def,mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_def,Pi.pow_apply] using!
      (((hf (r*s)).comp s ((hasDerivAt_id' s).const_mul r)).sub
        ((hasDerivAt_id' s).const_mul (G 0*r))).sub
          (((hasDerivAt_id' s).pow 2).const_mul (C*r^2/2))
  have hu (s : ℝ) (hs : 0 ≤ s) : u s ≤ 0 := by
    unfold u
    linear_combination hl s hs
  have hv := decreases hd hu zero_le_one
  simp only [w,mul_one,one_pow,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hv
  linarith only [hv]

theorem comparison {W g : ℝ → ℝ} (hd : ∀ s, HasDerivAt W (g s) s) (hz : W 0 = 0)
    (hq : ∀ s r, 0 ≤ δ + h*W s + r*g s + C*r^2/2) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    h*W t ≤ C*(h*t)^2/2*(1+x) + δ/x := by
  let w (s : ℝ) := (δ+h*W (t*s))/(s+x) - C*(h*t)^2/2*s
  let u (s : ℝ) := (h*(g (t*s)*t)*(s+x) - (δ+h*W (t*s)))/(s+x)^2 - C*(h*t)^2/2
  have hf (s : ℝ) (hs : 0 ≤ s) : HasDerivAt w (u s) s := by
    have hl := (((hd (t*s)).comp s ((hasDerivAt_id' s).const_mul t)).const_mul h).const_add δ
    have hu := (hl.div ((hasDerivAt_id' s).add_const x) (by positivity)).sub
      ((hasDerivAt_id' s).const_mul (C*(h*t)^2/2))
    simpa only [w,u,Function.comp_def,Pi.div_def,Pi.sub_def,mul_one] using! hu
  have hu (s : ℝ) (hs : 0 ≤ s) : u s ≤ 0 := by
    unfold u
    rw [sub_nonpos,div_le_iff₀ (by positivity)]
    linear_combination hq (t*s) (-h*t*(s+x))
  have hv := decreases hf hu zero_le_one
  simp only [w,mul_one,mul_zero,hz,add_zero,sub_zero,zero_add] at hv
  field_simp at hv ⊢
  linarith only [hv]


theorem optimize {A B w : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : ∀ x : ℝ, 0 < x → w ≤ A*(1+x)+B/x) : w ≤ A+Real.sqrt (4*A*B) := by
  by_contra! hw
  have hp : 0 < w-A := by linarith only [hw,Real.sqrt_nonneg (4*A*B)]
  have hh (x : ℝ) (hx : 0 < x) : (w-A)*x ≤ A*x^2+B := by
    have h := hu x hx
    rw [←sub_le_iff_le_add',le_div_iff₀ hx] at h
    linarith only [h]
  rcases ha.eq_or_lt with h|h
  · subst A
    have hf := hh ((B+1)/(w-0)) (by positivity)
    rw [mul_div_cancel₀ _ hp.ne',zero_mul,zero_add] at hf
    linarith only [hf]
  have hf := hh ((w-A)/(2*A)) (by positivity)
  field_simp at hf
  have hl : 4*A*B < (w-A)^2 := (Real.sqrt_lt (by positivity) hp.le).mp (by linarith only [hw])
  linarith only [hf,hl]

theorem path {W g : ℝ → ℝ} (hh : 0 < h) (hc : 0 ≤ C) (he : 0 ≤ δ)
    (hd : ∀ s, HasDerivAt W (g s) s) (hz : W 0 = 0)
    (hq : ∀ s r, 0 ≤ δ + h*W s + r*g s + C*r^2/2) (t : ℝ) :
    -δ/h ≤ W t ∧ W t ≤ C*h*t^2/2+Real.sqrt (2*C*δ)*|t| := by
  constructor
  · rw [div_le_iff₀ hh]
    linarith only [hq t 0]
  apply le_of_mul_le_mul_left _ hh
  have hu := optimize (A:=C*(h*t)^2/2) (by positivity) he (fun _ hx =>
    comparison hd hz hq t hx)
  refine hu.trans_eq ?_
  rw [show 4*(C*(h*t)^2/2)*δ=(2*C*δ)*(h*t)^2 by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hh]
  ring

end Squeezing.FieldRelease
