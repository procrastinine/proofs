module

public import Kpz.Profile.WaveSquareGenerator
public import Kpz.Profile.WaveSquareAnalyticSample

/-!
# Taylor estimates for a short edge

A bound on a disk of radius five controls three derivatives on the disk
of radius two. We use the cubic remainder before averaging over the
random incoming edge.
-/

@[expose] public section

noncomputable section

open Metric

namespace Kpz.Profile.UniformColour.Certificate.Square.Increments

variable {f : ℂ → ℂ} {r M : ℝ}

def coeff (f : ℂ → ℂ) := deriv (deriv f) 0 / 2

lemma deriv_control (hd : Differentiable ℂ f) (h : ∀ x : ℂ, ‖x‖ ≤ r+1 → ‖f x‖ ≤ M) :
    ∀ x : ℂ, ‖x‖ ≤ r → ‖deriv f x‖ ≤ M := by
  intro x hx
  rw [← div_one M]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    hd.differentiableOn.diffContOnCl ?_
  intro y hy
  have hy' := mem_sphere.mp hy
  rw [dist_eq_norm] at hy'
  exact h y (by linarith only [norm_sub_norm_le y x,hx,hy'])

lemma cubic (hd : Differentiable ℂ f) (hm : 0 ≤ M)
    (h : ∀ x : ℂ, ‖x‖ ≤ 2 → ‖deriv (deriv (deriv f)) x‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖f z - f 0 - z * deriv f 0 - z^2 * coeff f‖ ≤ M*‖z‖^3 := by
  let g (w : ℂ) := f w - w * deriv f 0 - w^2 * coeff f
  have hg (w : ℂ) : HasDerivAt g (deriv f w - deriv f 0 - 2*w*coeff f) w := by
    simpa only [one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using!
      (((hd w).hasDerivAt.sub ((hasDerivAt_id' w).mul_const (deriv f 0))).sub
        (((hasDerivAt_id' w).pow 2).mul_const (coeff f)))
  have hg₁ : deriv g = fun w => deriv f w - deriv f 0 - 2*w*coeff f := funext fun w => (hg w).deriv
  have hg₂ (w : ℂ) : deriv (deriv g) w = deriv (deriv f) w - deriv (deriv f) 0 := by
    rw [hg₁]
    have hu := (((hd.deriv w).hasDerivAt.sub_const (deriv f 0)).sub
      (((hasDerivAt_id' w).const_mul 2).mul_const (coeff f))).deriv
    refine hu.trans ?_
    unfold coeff
    ring
  have hy : deriv g 0 = 0 := by simp [hg₁]
  have hs : ∀ w ∈ closedBall (0:ℂ) ‖z‖, ‖deriv (deriv g) w‖ ≤ M*‖z‖ := by
    intro w hw
    rw [hg₂]
    have he := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (𝕜:=ℂ) (f:=deriv (deriv f)) (fun y _ => hd.deriv.deriv y)
        (fun y h' => h y ((mem_closedBall_zero_iff.mp h').trans hz))
        (mem_closedBall_self (norm_nonneg z)) hw
    rw [sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hm)
  have he := second_bound (fun w => (hg w).differentiableAt) hy (by positivity) hs
  rw [show f z - f 0 - z * deriv f 0 - z^2 * coeff f = g z - g 0 by unfold g; ring,
    show M*‖z‖^3 = M*‖z‖*‖z‖^2 by ring]
  exact he

lemma coefficients (hd : Differentiable ℂ f) (hm : 0 ≤ M)
    (h : ∀ x : ℂ, ‖x‖ ≤ 5 → ‖f x‖ ≤ M) :
    ‖deriv f 0‖ ≤ M ∧ ‖coeff f‖ ≤ M ∧
      ∀ z : ℂ, ‖z‖ ≤ 2 → ‖f z - f 0 - z * deriv f 0 - z^2 * coeff f‖ ≤ M*‖z‖^3 := by
  have h₁ := deriv_control (r:=4) hd (by norm_num; exact h)
  have h₂ := deriv_control (r:=3) hd.deriv (by norm_num; exact h₁)
  have h₃ := deriv_control (r:=2) hd.deriv.deriv (by norm_num; exact h₂)
  refine ⟨h₁ 0 (by simp),?_,fun _ => cubic hd hm h₃⟩
  rw [coeff,norm_div,Complex.norm_ofNat]
  linarith only [h₂ 0 (by simp),hm]

end Kpz.Profile.UniformColour.Certificate.Square.Increments
