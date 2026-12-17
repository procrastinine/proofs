import Kpz.ThermalPressure.Slope

/-!
# Controlling the first two logarithmic derivatives by the pressure coefficients
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


structure Estimate (f g : ℂ → ℂ) (K : ℝ) : Prop where
  constant : ‖f 0 - 1 - g 0‖ ≤ K
  linear : ‖slope f - deriv g 0‖ ≤ K
  quadratic : ‖bend f - deriv (deriv g) 0‖ ≤ K

variable {f g : ℂ → ℂ} {r M P K : ℝ}

lemma Estimate.mono (h : Estimate f g P) (hp : P ≤ K) :
    Estimate f g K :=
  ⟨h.constant.trans hp,h.linear.trans hp,h.quadratic.trans hp⟩

lemma cauchy_small (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hm : 0 ≤ M) (hb : ∀ z ∈ ball (0:ℂ) r, ‖f z - 1‖ ≤ M) :
    ‖f 0 - 1‖ ≤ cauchyCost r * M ∧ ‖deriv f 0‖ ≤ cauchyCost r * M ∧
    ‖deriv (deriv f) 0‖ ≤ cauchyCost r * M := by
  refine ⟨(hb _ (mem_ball_self hr)).trans (le_mul_of_one_le_left hm (cauchyCost_min hr)),?_⟩
  have ht := subtract_derivatives (g := fun _ => 0) hr hf (differentiable_const _).differentiableOn
    1 hm (by simpa only [sub_zero] using hb)
  simpa only [deriv_const',Pi.zero_apply,sub_zero] using ht

lemma cauchy_difference (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hm : 0 ≤ M) (hs : M ≤ 1/2) (hp : 0 ≤ P)
    (hb : ∀ z ∈ ball (0:ℂ) r, ‖f z - 1‖ ≤ M) (he : ∀ z ∈ ball (0:ℂ) r, ‖f z - 1 - g z‖ ≤ P) :
    Estimate f g (cauchyCost r * P + 6 * (cauchyCost r * M)^2) := by
  obtain ⟨h₀,h₁,h₂⟩ := cauchy_small hr hf hm hb
  have cha := cauchyCost_min hr
  have hc := zero_le_one.trans cha
  obtain ⟨ha,hb'⟩ := pressure_remainder (mul_nonneg hc hm) h₀
    ((hb _ (mem_ball_self hr)).trans hs) h₁ h₂
  obtain ⟨hu,hv⟩ := subtract_derivatives hr hf hg 1 hp he
  refine ⟨(he _ (mem_ball_self hr)).trans ((le_mul_of_one_le_left hp cha).trans
    (le_add_of_nonneg_right (by positivity))),?_,?_⟩
  · rw [add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (deriv f 0) _).trans
    exact add_le_add (ha.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))) hu
  · rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv (deriv f) 0) _).trans (add_le_add hb' hv)

end Kpz.ThermalPressure
