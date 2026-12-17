import Kpz.YangianCorrected.RationalSpin

/-!
# From a formal interchange to an operator norm estimate

Only the Taylor coefficients at the origin need to agree. The loss of
a factor of order `t²` in bounding the conjugated product on a complex
disc is absorbed by increasing the order of truncation by two powers
of the smaller register width.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Finset Metric Filter Topology Asymptotics

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {I : Type*} [Fintype I]
  {t p : ℕ} {d : ℝ}

def defect (P : Fin (t+1) → A) (d : ℝ) (X Y : ℂ → A) (a : ℂ) :=
  intertwiner P d a * X a * intertwiner P d (-a) - Y a

theorem differentiable_defect (P : Fin (t+1) → A) (hd : 0 < d) (ht : (t:ℝ) ≤ d)
    {X Y : ℂ → A} (hx : DifferentiableOn ℂ X (ball 0 (1/4)))
    (hy : DifferentiableOn ℂ Y (ball 0 (1/4))) :
    DifferentiableOn ℂ (defect P d X Y) (ball 0 (1/4)) := by
  have hi := differentiable_intertwiner P hd ht
  have hj : DifferentiableOn ℂ (fun a => intertwiner P d (-a)) (ball 0 (1/4)) :=
    hi.comp (differentiableOn_id.neg) (by
      intro z hz
      simpa [mem_ball] using hz)
  exact ((hi.mul hx).mul hj).sub hy

theorem interchange_estimate (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ht₀ : 1 ≤ t)
    {T Q : I → A} (hT : ∀ i, ‖T i‖ ≤ 2*d) {P : Fin (t+1) → A}
    (hr : ∀ i, casimir T * P i = (totalCas d i : ℂ) • P i)
    (hl : ∀ i, P i * casimir T = (totalCas d i : ℂ) • P i)
    (hp : ∀ i j, Commute (T j + Q j) (P i))
    (hn : ∀ i, ‖P i‖ ≤ 1)
    {X Y : ℂ → A} (hx : DifferentiableOn ℂ X (ball 0 (1/4)))
    (hy : DifferentiableOn ℂ Y (ball 0 (1/4)))
    (hi : ∀ z : ℂ, ‖z‖ < 1/4 → ∀ j, Commute (T j + Q j) (X z))
    {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ z : ℂ, ‖z‖ < 1/4 → ‖X z‖ ≤ K ∧ ‖Y z‖ ≤ K)
    (h₀ : defect P d X Y 0 = 0)
    (ho : defect P d X Y =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ order (p+2) t))
    {a : ℂ} (ha : ‖a‖ ≤ 1/8) :
    ‖defect P d X Y a‖ ≤ (4 * Real.exp (4 * ∑ j, ‖Q j‖) + 1) * K / (t:ℝ)^p := by
  let E := Real.exp (4 * ∑ j, ‖Q j‖)
  have he : 0 < E := Real.exp_pos _
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht₀
  have ht₂ : ((t:ℝ)+1)^2 ≤ 4*(t:ℝ)^2 := by nlinarith
  have ht₃ : (1:ℝ) ≤ (t:ℝ)^2 := one_le_pow₀ ht₁
  have hw (z : ℂ) (hz : ‖z‖ < 1/4) :
      ‖defect P d X Y z‖ ≤ ((4*E+1) * K) * (t:ℝ)^2 := by
    have hv := rational_bound hd ht hz.le hT hr hl hp hn (hi z hz)
    have hc := hu z hz
    refine (norm_sub_le ..).trans (le_trans (add_le_add hv hc.2) ?_)
    calc
      _ ≤ 4*(t:ℝ)^2 * E * K + (t:ℝ)^2 * K := by
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right ht₂ he.le) hc.1
          (norm_nonneg _) (by positivity)) (le_mul_of_one_le_left hk ht₃)
      _ = _ := by ring
  exact (small_defect (s:=t) (p:=p+2) (b:=1/4) (C:=((4*E+1)*K)*(t:ℝ)^2)
    (by norm_num) (by positivity) ht₀ (differentiable_defect P hd ht hx hy)
      h₀ hw ho (by linarith : ‖a‖ ≤ 1/4/2)).trans_eq (by
        rw [pow_add,mul_div_mul_right _ _ (by positivity)])

end Doublet
end Kpz.Yangian.Corrected
