module

public import Mbl.Counting.Quasimode

/-!
# The energy kernel of a return experiment

The average return probability is a weighted sum over energy
differences. The weights before time averaging sum to one, and the
kernel times the absolute energy difference is at most 2/T.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open Mbl.LateTime (mean mean_entry mean_coords mean_mul_right mean_interval_bound
  orbit_continuous phase phase_error continuous_phase norm_phase)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ} {E : K → ℝ} {T : ℝ}

/-- Squared modulus of the phase average in a window of length T. -/
def energyKernel (T v : ℝ) := ‖mean (phase v) T‖^2

lemma energyKernel_nonneg (T v : ℝ) : 0 ≤ energyKernel T v := sq_nonneg _

lemma energyKernel_le (hT : 0 < T) (v : ℝ) : energyKernel T v ≤ 1 := by
  have h : ‖mean (phase v) T‖ ≤ 1 := mean_interval_bound hT fun t _ => (norm_phase v t).le
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow _)

lemma energyKernel_first (hT : 0 < T) (v : ℝ) : energyKernel T v * |v| ≤ 2/T := by
  by_cases hz : v = 0
  · rw [hz, abs_zero, mul_zero]
    positivity
  have h : ‖mean (phase v) T‖ ≤ 1 := mean_interval_bound hT fun t _ => (norm_phase v t).le
  have hb := phase_error v hT
  rw [ite_eq_right hz, sub_zero, div_right_comm, le_div_iff₀ (abs_pos.mpr hz)] at hb
  have hh : energyKernel T v ≤ ‖mean (phase v) T‖ := by
    rw [energyKernel, sq]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg v)).trans hb

/-- Weight of one transition in one measured sector. -/
def spectralWeight (A : I → Matrix K K ℂ) (a : K × I × K) :=
  Complex.normSq (A a.2.1 a.1 a.2.2) / (Fintype.card K : ℝ)

omit [DecidableEq K] [Fintype I] in
lemma spectralWeight_nonneg (A : I → Matrix K K ℂ) (a : K × I × K) :
    0 ≤ spectralWeight A a := div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem spectralWeight_total [Nonempty K] (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) :
    ∑ a, spectralWeight (fun i => coords U (P i)) a = 1 := by
  have hs := sum_mass_initial hp (tracial K)
  rw [trace_tracial, Complex.one_re] at hs
  simp_rw [mass_tracial] at hs
  have he (i : I) : hsSq (P i) =
      (∑ j, ∑ k, Complex.normSq (coords U (P i) j k)) / (Fintype.card K : ℝ) := by
    rw [← coords_hsSq hU, hsSq_eq_sum]
  simp only [spectralWeight, Fintype.sum_prod_type]
  rw [sum_comm, ← hs]
  simp only [he, Finset.sum_div]

private lemma average_entry (hH : H.IsHermitian)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E)
    (X : Matrix K K ℂ) (T : ℝ) (i j : K) :
    coords U (mean (orbit H X) T) i j = mean (phase (E i-E j)) T * coords U X i j := by
  have hc := orbit_continuous hH X
  have hcu : Continuous (fun t => coords U (orbit H X t)) :=
    (continuous_const.mul hc).mul continuous_const
  rw [← mean_coords hc, ← mean_entry hcu]
  simp_rw [coords_orbit_apply hU he]
  exact mean_mul_right (continuous_phase _) _ _

/-- Spectral expression with all degeneracies included. -/
theorem spectral_return (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (he : coords U H = realDiag E) (T : ℝ) :
    triangular (returnProb P H) T =
      ∑ a : K × I × K, spectralWeight (fun i => coords U (P i)) a *
        energyKernel T (E a.1 - E a.2.2) := by
  rw [return_average hH hp]
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← coords_hsSq hU, hsSq_eq_sum]
  simp only [average_entry hH hU he, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
    spectralWeight, energyKernel, Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end Mbl.Counting
