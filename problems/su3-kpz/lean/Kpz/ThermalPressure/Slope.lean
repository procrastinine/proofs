import Kpz.ThermalPressure.Coefficient

/-!
# Two derivatives of a small end pressure
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


/-- First and second logarithmic derivatives at the centre. -/
def slope (f : ℂ → ℂ) := deriv f 0 / f 0

def bend (f : ℂ → ℂ) := deriv (deriv f) 0 / f 0 - (slope f)^2

def cauchyCost (r : ℝ) := 1 + 1/(r/2) + 2/(r/2)^2

variable {f g : ℂ → ℂ} {r M : ℝ}

lemma cauchyCost_min (hr : 0 < r) : 1 ≤ cauchyCost r := by
  unfold cauchyCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma cauchy (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hm : 0 ≤ M) (hb : ∀ z ∈ ball (0:ℂ) r, ‖f z‖ ≤ M) :
    ‖deriv f 0‖ ≤ cauchyCost r * M ∧ ‖deriv (deriv f) 0‖ ≤ cauchyCost r * M := by
  have hh : closedBall (0:ℂ) (r/2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have hc (j : ℕ) := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (half_pos hr) (hf.diffContOnCl_ball hh) (fun z hz => hb z (hh (sphere_subset_closedBall hz)))
  have hp : 0 ≤ 1/(r/2) := by positivity
  have hq : 0 ≤ 2/(r/2)^2 := by positivity
  constructor
  · have ht := hc 1
    norm_num at ht
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 1/(r/2) ≤ cauchyCost r by unfold cauchyCost; linarith) hm))
    exact le_of_eq (by ring)
  · have ht := hc 2
    norm_num [Nat.factorial,iteratedDeriv_succ] at ht
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 2/(r/2)^2 ≤ cauchyCost r by unfold cauchyCost; linarith) hm))
    exact le_of_eq (by ring)

lemma subtract_derivatives (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 r)) (c : ℂ)
    (hm : 0 ≤ M) (hb : ∀ z ∈ ball (0:ℂ) r, ‖f z - c - g z‖ ≤ M) :
    ‖deriv f 0 - deriv g 0‖ ≤ cauchyCost r * M ∧
    ‖deriv (deriv f) 0 - deriv (deriv g) 0‖ ≤ cauchyCost r * M := by
  have h := cauchy hr ((hf.sub_const c).sub hg) hm hb
  have he : deriv (fun z => f z - c - g z) =ᶠ[𝓝 (0:ℂ)] fun z => deriv f z - deriv g z := by
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    have hn := isOpen_ball.mem_nhds hz
    exact (((hf.differentiableAt hn).hasDerivAt.sub_const c).sub
      (hg.differentiableAt hn).hasDerivAt).deriv
  change ‖deriv (fun z => f z - c - g z) 0‖ ≤ _ ∧
    ‖deriv (deriv (fun z => f z - c - g z)) 0‖ ≤ _ at h
  rw [he.self_of_nhds,he.deriv_eq,deriv_fun_sub ((hf.analyticOnNhd isOpen_ball 0
    (mem_ball_self hr)).deriv.differentiableAt) ((hg.analyticOnNhd isOpen_ball 0
    (mem_ball_self hr)).deriv.differentiableAt)] at h
  exact h

lemma pressure_remainder (hm : 0 ≤ M) (h₀ : ‖f 0 - 1‖ ≤ M) (hs : ‖f 0 - 1‖ ≤ 1/2)
    (h₁ : ‖deriv f 0‖ ≤ M) (h₂ : ‖deriv (deriv f) 0‖ ≤ M) :
    ‖slope f - deriv f 0‖ ≤ 2*M^2 ∧
      ‖bend f - deriv (deriv f) 0‖ ≤ 6*M^2 := by
  have hf : 1/2 ≤ ‖f 0‖ := by
    have ha := norm_sub_norm_le (1:ℂ) (f 0)
    rw [norm_one,norm_sub_rev] at ha
    linarith
  have he : f 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy : ‖slope f‖ ≤ 2*M := by
    rw [slope,norm_div]
    exact (div_le_div₀ hm h₁ (by norm_num) hf).trans_eq (by ring)
  have ht (x : ℂ) (hx : ‖x‖ ≤ M) : ‖x/f 0 - x‖ ≤ 2*M^2 := by
    rw [show x/f 0 - x = x * (1 - f 0) / f 0 by field_simp,norm_div,norm_mul,norm_sub_rev]
    exact (div_le_div₀ (by positivity) (mul_le_mul hx h₀ (norm_nonneg _) hm)
      (by norm_num : (0:ℝ)<1/2) hf).trans_eq (by ring)
  refine ⟨ht _ h₁,?_⟩
  rw [bend,sub_right_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (ht _ h₂) (show ‖slope f ^ 2‖ ≤ (2*M)^2 from ?_)).trans_eq ?_)
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  · ring

end Kpz.ThermalPressure
