module

public import Squeezing.ExchangeStarConnection

@[expose] public section

/-!
# Uniform radial estimates for unbalanced stars

For |r| ≤ 1/2 the squared frequency stays bounded away from zero
for all real offsets. On this domain the two radial functions and
their first two derivatives are bounded uniformly on bounded time
intervals, because the variable inverse frequency belongs to [0,1].
-/

noncomputable section
namespace Squeezing.ExchangeStar.Rabi
open Radial Set

def G₁ (u l : ℝ) :=
  Ω * (2*u*Real.sin (u*l)/l^3 - 4*(1-Real.cos (u*l))/l^4)

def G₂ (u l : ℝ) :=
  Ω * (4*u^2*Real.cos (u*l)/l^4 - 20*u*Real.sin (u*l)/l^5 + 32*(1-Real.cos (u*l))/l^6)

def lower := (1-Ω^2)/4

theorem omega_four : 4 ≤ Ω := by unfold Ω; linarith [Real.two_le_pi]

theorem lower_nonpos : lower ≤ 0 := by unfold lower; nlinarith [omega_four]

theorem lower_pos {h : ℝ} (hh : lower ≤ h) : 0 < Ω^2+4*h := by unfold lower at hh; linarith

theorem radius_one {h : ℝ} (hh : lower ≤ h) : 1 ≤ radius h := by
  unfold lower at hh
  change 1 ≤ Real.sqrt _
  rw [Real.one_le_sqrt]
  linarith

theorem lower_le {r : ℝ} (hr : |r| ≤ 1/2) (z : ℝ) : lower ≤ z^2-Ω*r*z := by
  have hp : 0 ≤ 1/4-r^2 := by nlinarith [sq_abs r,pow_le_pow_left₀ (abs_nonneg r) hr 2]
  unfold lower
  nlinarith [sq_nonneg (z-Ω*r/2),mul_nonneg (sq_nonneg Ω) hp,omega_four]

theorem radius_shift (r z : ℝ) : radius (z^2-Ω*r*z) = L r z := by
  unfold radius L
  congr 1
  ring

theorem radius_base (z : ℝ) : radius (z^2) = L 0 z := by simp [radius,L]

theorem G₀_deriv (u : ℝ) {h : ℝ} (hh : lower ≤ h) :
    HasDerivAt (fun x => G₀ u (radius x)) (G₁ u (radius h)) h := by
  have hl := radius_deriv_of_pos (lower_pos hh)
  have hp : radius h ≠ 0 := (Real.sqrt_pos.mpr (lower_pos hh)).ne'
  have hc := (((hl.const_mul u).cos.const_sub 1).const_mul Ω).div (hl.pow 2) (pow_ne_zero _ hp)
  convert hc using 1
  · rfl
  norm_num [G₁]
  field_simp
  ring

theorem G₁_deriv (u : ℝ) {h : ℝ} (hh : lower ≤ h) :
    HasDerivAt (fun x => G₁ u (radius x)) (G₂ u (radius h)) h := by
  have hl := radius_deriv_of_pos (lower_pos hh)
  have hp : radius h ≠ 0 := (Real.sqrt_pos.mpr (lower_pos hh)).ne'
  have hu := hl.const_mul u
  have hc := ((hu.sin.const_mul (2*u)).div (hl.pow 3) (pow_ne_zero _ hp)).sub
    (((hu.cos.const_sub 1).const_mul 4).div (hl.pow 4) (pow_ne_zero _ hp))
  convert hc.const_mul Ω using 1
  · rfl
  norm_num [G₂,omega_pos.ne']
  field_simp
  ring

private def envelope (u x s c : ℝ) :=
  |2*Ω*(u*x^2 - s*x^3)| +
  |2*Ω*(-4*u*x^4 - 2*u*c*x^4 + 6*s*x^5)| +
  |2*Ω*(32*u*x^6 + 28*u*c*x^6 + 4*u^2*s*x^5 - 60*s*x^7)| +
  |Ω*(1-c)*x^2| +
  |Ω*(2*u*s*x^3 - 4*(1-c)*x^4)| +
  |Ω*(4*u^2*c*x^4 - 20*u*s*x^5 + 32*(1-c)*x^6)|

structure Bounded (C K : ℝ) : Prop where
  pos : 0 < K
  F₀_le : ∀ {u h : ℝ}, |u| ≤ C → lower ≤ h → |F₀ u (radius h)| ≤ K
  F₁_le : ∀ {u h : ℝ}, |u| ≤ C → lower ≤ h → |F₁ u (radius h)| ≤ K
  F₂_le : ∀ {u h : ℝ}, |u| ≤ C → lower ≤ h → |F₂ u (radius h)| ≤ K
  G₀_le : ∀ {u h : ℝ}, |u| ≤ C → lower ≤ h → |G₀ u (radius h)| ≤ K
  G₁_le : ∀ {u h : ℝ}, |u| ≤ C → lower ≤ h → |G₁ u (radius h)| ≤ K
  G₂_le : ∀ {u h : ℝ}, |u| ≤ C → lower ≤ h → |G₂ u (radius h)| ≤ K

theorem bounded (C : ℝ) : ∃ K, Bounded C K := by
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => envelope p.1 p.2.1 p.2.2.1 p.2.2.2
  have hf : Continuous f := by unfold f envelope; fun_prop
  have hc : IsCompact (Icc (-C) C ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hs (u h : ℝ) (hu : |u| ≤ C) (hh : lower ≤ h) :
      |F₀ u (radius h)| + |F₁ u (radius h)| + |F₂ u (radius h)| +
      |G₀ u (radius h)| + |G₁ u (radius h)| + |G₂ u (radius h)| ≤ |K|+1 := by
    have hp := radius_one hh
    have ht := hK (u,(radius h)⁻¹,Real.sin (u*radius h),Real.cos (u*radius h))
      ⟨abs_le.mp hu,⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ hp⟩,
        abs_le.mp (Real.abs_sin_le_one _),abs_le.mp (Real.abs_cos_le_one _)⟩
    rw [Real.norm_eq_abs] at ht
    have hi := (le_abs_self _).trans ht
    apply le_trans _ ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
    simpa only [f,envelope,F₀,F₁,F₂,G₀,G₁,G₂,div_eq_mul_inv,inv_pow] using hi
  refine ⟨|K|+1,?_⟩
  constructor
  · positivity
  all_goals
    intro u h hu hh
    have ht := hs u h hu hh
    linarith only [ht,abs_nonneg (F₀ u (radius h)),abs_nonneg (F₁ u (radius h)),
      abs_nonneg (F₂ u (radius h)),abs_nonneg (G₀ u (radius h)),abs_nonneg (G₁ u (radius h)),
      abs_nonneg (G₂ u (radius h))]

end Squeezing.ExchangeStar.Rabi
