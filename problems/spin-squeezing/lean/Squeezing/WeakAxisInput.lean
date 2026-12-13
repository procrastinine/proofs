module

public import Squeezing.WeakAxisInitial

@[expose] public section

/-!
# Resolving the polarized state into two parts with different spin bounds
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {g c h t a : ℝ} {v w : Space N}

open Clipped.Path (cycleBonds cycleEnergy)
variable {r : ℕ} {y z : ℝ}

variable {b : ℕ} {φ : Space N}

/-- Two comparison lengths, one for the energy and one for the reversed pair. -/
structure Window (N r b : ℕ) (g a h : ℝ) : Prop extends Interval N r g a where
  start : 0 < b
  stop : b < N
  energy : h = 1/(b:ℝ)^2
  ambient : g*a ≤ h
  wide : 2*g ≤ h
  fit : a*b ≤ N

structure Cut (N r b : ℕ) [NeZero N] (g a h : ℝ) (φ : Space N) : Prop extends
    Window N r b g a h where
  unit : ‖φ‖ ≤ 1
  equation : -I • (generator N g φ) = (h:ℂ) • (φ-plusX N)
  low : ‖generator N g φ‖ ≤ 3*g*Real.sqrt N/Real.sqrt b
  high : h*‖plusX N-φ‖^2 + |expval (generator N g) (plusX N-φ)| ≤ 14*g^2*N*b


namespace Window
variable (p : Window N r b g a h)
include p

theorem exists_cut : ∃ φ, Cut N r b g a h φ := by
  obtain ⟨φ,h₁,h₂,h₃,h₄⟩ :=
    split p.start p.stop p.positive p.energy p.ambient p.toInterval.kinetic_bound
  exact ⟨φ,p,h₁,h₂,h₃,h₄⟩

omit [NeZero N] in
theorem two : 1 < N := by
  have := p.start
  have := p.stop
  omega

omit [NeZero N] in
theorem hp : 0 < h := lt_of_lt_of_le (mul_pos (by norm_num) p.positive) p.wide

omit [NeZero N] in
theorem absorb : g*a ≤ h*(g*N*b) := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast p.start
  rw [p.energy]
  field_simp
  have hg := p.positive
  linear_combination g*p.fit

end Window

namespace Cut
variable (p : Cut N r b g a h φ)
include p

theorem high_budget : expval (budget N g a) (plusX N-φ) ≤ 56*g^2*N*b := by
  rw [budget_eval]
  have hi := le_abs_self (expval (generator N g) (plusX N-φ))
  linarith only [p.high,hi,abs_nonneg (expval (generator N g) (plusX N-φ)),
    mul_le_mul_of_nonneg_right p.ambient (sq_nonneg ‖plusX N-φ‖)]

theorem low_budget : expval (budget N g a) φ ≤ 28*g^2*N*b + 4*g*a := by
  have hh := p.toWindow.hp
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.toInterval.large
  have hu : ‖φ‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) p.unit 2
  rw [budget_eval,budget_parts p.toWindow.two p.equation]
  have hi := neg_le_abs (expval (generator N g) (plusX N-φ))
  linarith only [p.high,hi,mul_nonneg hh.le (sq_nonneg ‖plusX N-φ‖),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ g*a by positivity)]

theorem split_dot : (⟪plusX N,φ⟫_ℂ).re = ‖φ‖^2 := by
  have h0 := torque_parts 1 (star_one _) p.equation
  have hz : torque (generator N g) 1 = 0 := by
    change I • (generator N g * 1 - 1 * generator N g) = 0
    simp
  rw [hz,eval_one,one_apply_eq_self,show expval (0:Op N) φ = 0 by simp [expval]] at h0
  have hh := p.toWindow.hp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left (by positivity))).symm

theorem high_count : expval (count N) (plusX N-φ) ≤ 100*(g*N*b) := by
  have ht := p.toInterval.drive φ (le_refl 1)
  rw [one_mul,torque_parts _ (count_star _) p.equation,count_plus,p.split_dot] at ht
  have h1 := (le_abs_self _).trans ht
  have h2 := mul_le_mul_of_nonneg_right (show g ≤ h from
    le_trans (by linarith only [p.positive] : g ≤ 2*g) p.wide)
    (sub_nonneg.mpr (count_nn φ))
  have h3 := mul_le_mul_of_nonneg_left (show ‖φ‖^2 ≤ 1 by
    simpa using pow_le_pow_left₀ (norm_nonneg _) p.unit 2) p.positive.le
  have h4 := mul_le_mul_of_nonneg_left p.toInterval.large p.positive.le
  apply (mul_le_mul_iff_right₀ p.toWindow.hp).mp
  rw [count_parts]
  have h5 := mul_le_mul_of_nonneg_right p.wide
    (show 0 ≤ g*N*b by have := p.positive; positivity)
  linarith only [h1,h2,h3,h4,p.toWindow.absorb,p.low_budget,
    p.high,abs_nonneg (expval (generator N g) (plusX N-φ)),h5,
    mul_nonneg p.toWindow.hp.le (show 0 ≤ g*N*b by have := p.positive; positivity)]


theorem low_energy : ‖budget N g a φ‖ ≤ 6*g*(a+Real.sqrt N / Real.sqrt b) := by
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.toInterval.large
  rw [budget,add_apply,smul_apply,smul_apply,one_apply_eq_self]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hp : 0 ≤ g*a := by positivity
  linear_combination 2*p.low + (4*g*a)*p.unit + 2*hp

theorem low_count : ‖count N φ‖ ≤ 62*(a+Real.sqrt N/Real.sqrt b) := by
  have hp := p.toWindow.hp
  have ha := p.toInterval.large
  have hd : 1 ≤ a+Real.sqrt N/Real.sqrt b := le_add_of_le_of_nonneg ha (by positivity)
  by_cases he : ‖count N φ‖ = 0
  · rw [he]; linarith only [hd]
  have hn := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  have hi := p.toInterval.moment (le_refl 1) φ
  have hs : star (count N * count N) = count N * count N := by rw [star_mul,count_star]
  rw [one_mul,torque_parts _ hs p.equation,square_form (count_star _),
    mul_apply_eq_comp,count_plus,count_plus] at hi
  have hr : (⟪plusX N,φ⟫_ℂ).re ≤ ‖count N φ‖ := by
    apply (Complex.re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    rw [plusX_norm,one_mul]
    exact count_norm _
  have hl : h*‖count N φ‖ ≤ 2*h + 20*‖budget N g a φ‖ := by
    apply (mul_le_mul_iff_right₀ hn).mp
    linear_combination ((le_abs_self _).trans hi) + (2*h)*hr + (‖count N φ‖^2)*p.wide
  apply (mul_le_mul_iff_right₀ hp).mp
  have hd0 := zero_le_one.trans hd
  linear_combination hl + 20*p.low_energy + (2*h)*hd +
    (60*(a+Real.sqrt N/Real.sqrt b))*p.wide

theorem low_flow (t : ℝ) :
    ‖count N (flow N g t φ)‖ ≤ 62*(a+Real.sqrt N/Real.sqrt b)*(1+g*|t|)^2 := by
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.toInterval.large
  apply (p.toInterval.moment_flow φ t).trans
  conv_rhs => rw [sq,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : 0 ≤ g*(a+Real.sqrt N/Real.sqrt b)*|t| := by positivity
  linarith only [p.low_count,mul_le_mul_of_nonneg_right p.low_energy (abs_nonneg t),hh]

theorem high_flow (t : ℝ) :
    expval (count N) (flow N g t (plusX N-φ)) ≤ 112*(g*N*b)*(1+g*|t|)^2 := by
  have hg := p.positive
  apply (p.toInterval.mean_flow (plusX N-φ) t).trans
  conv_rhs => rw [sq,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [p.high_count,mul_le_mul_of_nonneg_right p.high_budget (abs_nonneg t),
    show 0 ≤ g*N*b by positivity]

end Cut
end Squeezing.WeakAxis
