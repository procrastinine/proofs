module

public import Quench.Potts.Marks.Harmonic

/-!
# Quadrature of a thermal harmonic with nonuniform cell errors

Separate estimates on each cell allow the two end cells to carry
larger errors. The same harmonic convention is used in the integral
and the finite sum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Arc

open Real MeasureTheory Set

variable {M : ℕ} [NeZero M]

def node (M i : ℕ) := (i:ℝ) / M

omit [NeZero M] in
theorem node_add (i : ℕ) : node M (i+1) = node M i + 1/M := by
  rw [node,node,Nat.cast_add,Nat.cast_one,add_div]

theorem node_mem {i : ℕ} (hi : i ≤ M) : node M i ∈ Icc (0:ℝ) 1 := by
  have hm := NeZero.pos M
  exact ⟨div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hi)⟩

omit [NeZero M] in
theorem node_le (i : ℕ) : node M i ≤ node M (i+1) :=
  by rw [node_add];exact le_add_of_nonneg_right (by positivity)

theorem interval_grid (F : ℝ → ℂ) (G : Fin M → ℂ) (E : Fin M → ℝ)
    (hf : IntervalIntegrable F volume 0 1)
    (he : ∀ i : Fin M, ∀ τ ∈ Icc (node M i.val) (node M (i.val+1)), ‖F τ - G i‖ ≤ E i) :
    ‖(∫ τ in (0:ℝ)..1, F τ) - (M:ℂ)⁻¹ * ∑ i, G i‖ ≤ (∑ i, E i) / M := by
  have hm := NeZero.pos M
  have hi (i : ℕ) (hi : i < M) :
      IntervalIntegrable F volume (node M i) (node M (i+1)) := by
    apply hf.mono_set
    rw [Set.uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc (node_mem hi.le) (node_mem hi)
  have hs := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [← Fin.sum_univ_eq_sum_range,
    show node M 0 = 0 by simp [node],show node M M = 1 by rw [node,div_self (by positivity)]] at hs
  rw [← hs,Finset.mul_sum,← sum_sub_distrib,Finset.sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := node M i.val) (b := node M (i.val+1)) (C := E i)
    (f := fun τ => F τ - G i)
    (fun τ hτ => he i τ (by
      rw [uIoc_of_le (node_le _)] at hτ
      exact Ioc_subset_Icc_self hτ))
  rw [intervalIntegral.integral_sub (hi _ i.isLt) intervalIntegrable_const,
    intervalIntegral.integral_const,show node M (i.val+1)-node M i.val=1/M by
      rw [node_add,add_sub_cancel_left],abs_of_pos (by positivity),Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,one_div,mul_one_div] at hb
  exact hb

omit [NeZero M] in
theorem harmonic_change (k : ℤ) (τ σ : ℝ) :
    ‖harmonic k τ - harmonic k σ‖ ≤ 4*π*|(k:ℝ)| * |τ-σ| := by
  let z := -(2*π:ℂ) * Complex.I * k * (↑(τ-σ:ℝ))
  have he : harmonic k τ - harmonic k σ = (Complex.exp z - 1) * harmonic k σ := by
    rw [sub_mul,one_mul,harmonic,harmonic,← Complex.exp_add]
    unfold z
    rw [Complex.ofReal_sub,mul_sub,sub_add_cancel]
  have hz : ‖z‖ = 2*π*|(k:ℝ)| * |τ-σ| := by
    unfold z
    rw [norm_mul,Complex.norm_real]
    simp [Complex.norm_real,abs_of_pos pi_pos]
  have hu : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
    rcases le_total ‖z‖ 1 with h|h
    · exact Complex.norm_exp_sub_one_le h
    have hx : ‖Complex.exp z‖ = 1 := harmonic_norm k (τ-σ)
    exact (norm_sub_le _ _).trans (by rw [hx,norm_one];linarith)
  rw [he,norm_mul,harmonic_norm,mul_one]
  exact hu.trans_eq (by rw [hz];ring)

end Quench.Potts.Arc
