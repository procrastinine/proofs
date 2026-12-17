import Kpz.ThermalPressure.Difference
import Kpz.ThermalPressure.Bulk

/-!
# A dimension-independent estimate for the logarithmic response of an end
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable {η θ : Bond d} {r C δ ε : ℝ} {X Y A B : Term α d}

omit [NeZero d] [Nonempty α] in
lemma Approximation.actual (p : Approximation X Y A B δ ε) :
    ‖X‖ + ‖Y‖ ≤ δ := by
  have hp : (1:ℂ) ∈ ball (0:ℂ) ε⁻¹ := by
    rw [mem_ball_zero_iff,norm_one,one_lt_inv₀ p.gain]
    exact p.close.trans_lt (by norm_num)
  simpa [blend] using p.blended 1 hp

def pricing (r C δ ε : ℝ) :=
  cauchyCost r * (4 * (8*C*δ^2) * ε + 16*C*δ^3) + 6 * (cauchyCost r * (8*C*δ^2))^2

lemma Disk.estimate (h : Disk η θ r C) (p : Approximation X Y A B δ ε)
    (hs : 8*C*δ^2 ≤ 1/2) :
    Estimate (fun z => gauge η θ z X Y) (fun z => quad η θ z A B) (pricing r C δ ε) := by
  have hc := h.cost
  have hδ := p.size
  have hε := p.gain
  have hg : DifferentiableOn ℂ (fun z => quad η θ z A B) (ball 0 r) :=
    fun _ hz => (h.quad_analytic hz _ _).differentiableAt.differentiableWithinAt
  exact cauchy_difference h.radius (h.gauge_diff
    (p.actual.trans (p.small.trans (by norm_num)))) hg (by positivity) hs (by positivity)
    (fun _ hz => h.gauge_quad hz p.size p.small p.actual p.traceless.1 p.traceless.2)
    (fun _ hz => h.remainder hz p)

lemma pricing_bound (hr : 0 < r) (hc : 1 ≤ C) {A : ℝ} (ha : 0 ≤ A)
    (hd : 0 ≤ δ) (hs : δ ≤ 1) (hg : δ ≤ ε) :
    pricing r C (A * δ) ε ≤ pricing r C A 1 * (δ^2 * ε) := by
  have hk := zero_le_one.trans (cauchyCost_min hr)
  have h₁ : δ^3 ≤ δ^2 * ε := by rw [pow_succ];gcongr
  have h₂ : δ^4 ≤ δ^2 * ε := calc
    δ^4 = δ^2 * (δ * δ) := by ring
    _ ≤ δ^2 * ε := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right hd hs).trans hg) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ cauchyCost r * (16*C*A^3) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 6 * (cauchyCost r * (8*C*A^2))^2 by positivity)
  unfold pricing
  linarith only [h₃,h₄]

end Kpz.ThermalPressure
