import Kpz.ThermalCurrent.VertexLaurentWaveRange

/-!
# From the final Gibbs norm to the spatial wave estimate
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

open Kpz.ThermalTransport Kpz.ThermalTransport.Train
namespace Kpz.ThermalCurrent.Laurent.Powers

variable {a M i r p J d : ℕ} [NeZero d] {η : Bond d} {β C H V D Q : ℝ}


namespace Budget

def constant (B : Budget η β) := 3 * (1 + (B.top + 1)) + 1

lemma constant_pos (B : Budget η β) : 0 < B.constant := by
  have := B.top_pos
  unfold constant
  positivity

namespace Range

variable {B : Budget η β} (h : B.Range a M r J)

include h

lemma wave_length :
    J * (B.dual r * size B.top a M M r) ≤ (slack a M r)^2 := by
  have hl := zero_lt_one.trans_le B.leak_one
  have hd := B.dual_nonneg r
  have ht := B.top_pos
  refine le_trans ?_ h.length
  refine mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_left (by positivity))
    ?_ (size_nonneg ht.le _ _ _ _) (by positivity)) (Nat.cast_nonneg J)
  exact (size_le ht.le _ _ _ h.radius).trans (le_add_of_nonneg_right ht.le)

lemma wave_size (ha : 1 ≤ a) (hM : 1 ≤ M) :
    waveFactor r J * (B.amount a M M r + (size B.top a M M r + slack a M r)) +
      J * B.dual r ≤ B.constant * Real.sqrt J / (r:ℝ)^(a*(M-1)) := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast h.radius.le
  have hp := zero_lt_one.trans_le hr
  have hs : slack a M r ≤ 1 / (r:ℝ)^exponent a M :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr (Nat.le_succ _))
  have hu : J * B.dual r ≤ Real.sqrt J / (r:ℝ)^exponent a M := by
    rcases Nat.eq_zero_or_pos J with hJ|hJ
    · simp [hJ]
    exact h.transfer.trans (hs.trans (div_le_div_of_nonneg_right
      (Real.one_le_sqrt.mpr (by exact_mod_cast hJ)) (by positivity)))
  have hf : waveFactor r J ≤ 3 * r * Real.sqrt J :=
    mul_le_mul_of_nonneg_right (by linarith : 2*(r:ℝ)+1 ≤ 3*r) (Real.sqrt_nonneg _)
  have ht := B.top_pos
  rw [size,rate_final ha hM]
  apply (add_le_add (mul_le_mul hf (add_le_add (h.total_error le_rfl) (add_le_add le_rfl hs))
    (by have := B.amount_nonneg a M M r; have := slack_nonneg a M r; positivity)
    (by positivity)) hu).trans
  have hx : Real.sqrt J / (r:ℝ)^exponent a M ≤ Real.sqrt J / (r:ℝ)^(a*(M-1)) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (pow_le_pow_right₀ hr (Nat.le_succ _))
  refine (add_le_add le_rfl hx).trans ?_
  unfold constant exponent
  rw [pow_succ]
  field_simp
  exact le_of_eq (by ring)

end Range
end Budget

end Kpz.ThermalCurrent.Laurent.Powers
