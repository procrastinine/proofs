import Kpz.ThermalPressure.Coefficient

/-!
# Tail bounds for bounded holomorphic perturbations
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


/-- A dimensionless perturbation radius, written reciprocally. -/
structure Tube (f : ℂ → ℂ) (δ M : ℝ) : Prop where
  positive : 0 < δ
  small : δ ≤ 1/4
  cost : 0 ≤ M
  diff : DifferentiableOn ℂ f (ball 0 δ⁻¹)
  bound : ∀ z ∈ ball (0:ℂ) δ⁻¹, ‖f z‖ ≤ M

namespace Tube

variable {f : ℂ → ℂ} {δ M : ℝ} (h : Tube f δ M)

def term (f : ℂ → ℂ) (j : ℕ) := (j.factorial:ℂ)⁻¹ * iteratedDeriv j f 0

include h

lemma power (j : ℕ) :
    ‖term f j‖ ≤ M * (2*δ)^j := by
  have hp := h.positive
  have hm : 0 < (2*δ)⁻¹ := by positivity
  have hl : closedBall (0:ℂ) (2*δ)⁻¹ ⊆ ball 0 δ⁻¹ :=
    closedBall_subset_ball (by
      simpa only [one_div] using one_div_lt_one_div_of_lt hp (show δ < 2*δ by linarith))
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hm
    (h.diff.diffContOnCl_ball hl)
    (fun z hz => h.bound z (hl (sphere_subset_closedBall hz)))
  rw [term,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
  have hf : 0 < (j.factorial:ℝ) := by positivity
  rw [inv_pow,div_inv_eq_mul]
  field_simp

lemma series : HasSum (term f) (f 1) := by
  have hp := h.positive
  have hδ := h.small
  have h₁ : (1:ℂ) ∈ ball (0:ℂ) δ⁻¹ := by
    rw [mem_ball_zero_iff,norm_one,one_lt_inv₀ hp]
    linarith
  convert Complex.hasSum_taylorSeries_on_ball h.diff h₁ using 1
  funext j
  simp only [term,smul_eq_mul,sub_zero,one_pow]
  ring

lemma tail (n : ℕ) :
    ‖f 1 - ∑ j ∈ Finset.range n, term f j‖ ≤ 2*M*(2*δ)^n := by
  have hp := h.positive
  have hδ := h.small
  have hM := h.cost
  have hs := (hasSum_nat_add_iff' n).mpr h.series
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ 2*δ by positivity)
    (show 2*δ < 1 by linarith)).mul_left (M*(2*δ)^n)
  refine (hs.norm_le_of_bounded hg ?_).trans ?_
  · intro j
    apply (h.power _).trans_eq
    rw [pow_add];ring
  · have hb : (1-2*δ)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-2*δ)]
      linarith
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

lemma linear : ‖f 1 - f 0‖ ≤ 4*M*δ := by
  have ht := h.tail 1
  simpa [term,show 2*M*(2*δ) = 4*M*δ by ring] using ht

lemma quadratic (hf : f 0 = 1) (hd : deriv f 0 = 0) :
    ‖f 1 - 1‖ ≤ 8*M*δ^2 := by
  have ht := h.tail 2
  simpa [Finset.sum_range_succ,term,hf,hd,show 2*M*(2*δ)^2 = 8*M*δ^2 by ring] using ht

lemma cubic (hf : f 0 = 1) (hd : deriv f 0 = 0) :
    ‖f 1 - 1 - secondCoeff f‖ ≤ 16*M*δ^3 := by
  have ht := h.tail 3
  rw [sub_sub,secondCoeff_eq]
  simpa [Finset.sum_range_succ,term,hf,hd,show 2*M*(2*δ)^3 = 16*M*δ^3 by ring,
    show Nat.factorial 2 = 2 by rfl] using ht

end Tube

end Kpz.ThermalPressure
