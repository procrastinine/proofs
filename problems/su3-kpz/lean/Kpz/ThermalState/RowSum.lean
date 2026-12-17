import Kpz.ThermalState.Variance

/-!
# Summing exponentially small entries

A matrix with entries bounded by a geometric sequence in the distance
acts on square summable sequences with norm at most the mass of that
sequence. At ratio one half the mass is three.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {d n : ℕ} [NeZero d]

theorem geomMass_half : geomMass (1/2) = 3 := by
  let ρ : ℝ := 1/2
  have hs : Summable (fun z : ℤ => ρ ^ z.natAbs) := geom_summable (by norm_num [ρ]) (by norm_num [ρ])
  have ht (m : ℕ) : ρ ^ (m:ℤ).natAbs + ρ ^ (-(m+1:ℤ)).natAbs = (1+ρ) * ρ^m := by
    rw [Int.natAbs_neg, ← Int.natCast_succ, Int.natAbs_natCast, Int.natAbs_natCast, pow_succ]
    ring
  change ∑' z : ℤ, ρ ^ z.natAbs = _
  rw [← tsum_nat_add_neg_add_one hs]
  simp only [ht, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (by norm_num [ρ]) (by norm_num [ρ])]
  norm_num [ρ]

lemma offset_swap (i j : Fin n) : (offset i j).natAbs = (offset j i).natAbs := by
  unfold offset
  omega

theorem geom_quadratic {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (s : Finset (Fin n))
    (f : Fin n → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, f i * f j * ρ ^ (offset i j).natAbs ≤
      geomMass ρ * ∑ i ∈ s, (f i)^2 := by
  let term (i j : Fin n) := (f i)^2 * ρ ^ (offset i j).natAbs
  have hterm (i j : Fin n) : f i * f j * ρ ^ (offset i j).natAbs ≤
      term i j / 2 + term j i / 2 := by
    unfold term
    rw [offset_swap j i]
    linarith [mul_nonneg (sq_nonneg (f i - f j)) (pow_nonneg hr (offset i j).natAbs)]
  have hsum : ∑ i ∈ s, ∑ j ∈ s, term i j ≤ geomMass ρ * ∑ i ∈ s, (f i)^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold term
    rw [← Finset.mul_sum, mul_comm (geomMass ρ)]
    exact mul_le_mul_of_nonneg_left (sum_offset_pow hr hr' i s) (sq_nonneg _)
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j) ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => term j i), add_halves]
  exact hsum

theorem geom_half_quadratic (s : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, f i * f j * (1/2) ^ (offset i j).natAbs ≤
      3 * ∑ i ∈ s, (f i)^2 := by
  rw [← geomMass_half]
  exact geom_quadratic (by norm_num) (by norm_num) _ _

end Kpz.ThermalState
