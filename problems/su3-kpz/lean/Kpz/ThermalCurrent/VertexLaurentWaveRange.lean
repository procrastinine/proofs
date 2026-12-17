import Kpz.ThermalCurrent.VertexLaurentWaveBudget

/-!
# Uniform error bookkeeping through the multiscale recursion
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


namespace Budget.Range

variable {B : Budget η β} (h : B.Range a M r J)

include h

lemma ready (i : ℕ) :
    WaveReady η β 1 B.leak r J (size B.top a M i r) (B.dual r) (slack a M r) := by
  have hd := B.dual_nonneg r
  have hc := zero_le_one.trans B.leak_one
  have hv := size_le B.top_pos.le a M i h.radius
  refine ⟨h.radius.le,B.projection,B.leak_one,size_nonneg B.top_pos.le a M i r,hd,
    slack_nonneg _ _ _,?_,?_⟩
  · rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ B.coeff_big) (by positivity)
    exact mul_le_mul_of_nonneg_left hv (sliceCost_pos _ _ _ _ (by norm_num)).le
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hv hv) (by positivity)) (Nat.cast_nonneg J)) h.length

lemma headroom (hi : i ≤ M) : B.spent i r ≤ 1 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.radius)
  rw [spent,← mul_div_assoc,div_le_one hp]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) B.gate_pos.le).trans h.ends

lemma spend_more (i : ℕ) : B.spent i r +
    copies a r * (B.gate / levelAt a M i r) ≤ B.spent (i+1) r := by
  unfold spent
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add le_rfl (cost_per_stack B.gate_pos.le a M i h.radius)

lemma total_error (hi : i ≤ M) :
    B.amount a M i r ≤ 1 / (r:ℝ)^exponent a M := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.radius)
  have ht := B.cost_pos
  have hg := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)).trans h.errors
  rw [amount,slack,pow_succ]
  calc
    _ = ((i:ℝ)*(B.cost*2))*(1/((r:ℝ)^exponent a M * r)) := by ring
    _ ≤ (r:ℝ)*(1/((r:ℝ)^exponent a M * r)) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by field_simp

lemma price_le (hi : i < M) :
    slicePrice η β 1 B.leak r (size B.top a M i r) (B.dual r) (slack a M r)
      (copies a r * (B.gate / levelAt a M i r)) ≤ B.cost * slack a M r := by
  have hd := h.decay
  have hc := zero_le_one.trans B.leak_one
  have hv := size_le B.top_pos.le a M i h.radius
  have hp := loss_per_stack B.gate_pos.le B.top_pos.le a hi h.radius
  have ht : (1/2:ℝ)^r ≤ slack a M r :=
    (le_mul_of_one_le_left (by positivity) B.coeff_one).trans hd
  have hx := mul_le_mul ht hv (size_nonneg B.top_pos.le _ _ _ _) (slack_nonneg _ _ _)
  rw [slicePrice,removal,add_mul (_ * (_ * _)) _ (size _ _ _ _ _)]
  refine le_trans (b:= (B.leak * slack a M r + B.leak *
    (slack a M r + (B.gate * B.top * slack a M r + slack a M r * B.top))) *
      splitCost η β 1 ^ 2 + slack a M r) ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hd hc)
        (mul_le_mul_of_nonneg_left (add_le_add hd (add_le_add hp hx)) hc))
      (sq_nonneg _)) le_rfl
  unfold cost
  exact le_of_eq (by ring)

lemma update (hi : i ≤ M) : B.dual r + imagCost β η 1 * (B.raw / (r:ℝ)^(a*i))
    + B.amount a M i r ≤ size B.top a M i r := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast h.radius.le
  have hp : 0 < (r:ℝ) := zero_lt_one.trans_le hr
  have hg := h.total_error hi
  have hc : 0 ≤ imagCost β η 1 * B.raw :=
    (mul_pos (imagCost_pos _ _ _) B.raw_pos).le
  have hx : 1 / (r:ℝ)^exponent a M ≤ 1 / (r:ℝ)^rate a M i :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr (min_le_right _ _))
  have hd : B.dual r ≤ 1 / (r:ℝ)^rate a M i := h.decay.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr
      ((min_le_right _ _).trans (Nat.le_succ _))))
  have hj := div_le_div_of_nonneg_left hc (by positivity : 0 < (r:ℝ)^rate a M i)
    (pow_le_pow_right₀ hr (show rate a M i ≤ a*i from min_le_left _ _))
  rw [←mul_div_assoc]
  refine (add_le_add (add_le_add hd hj) (hg.trans hx)).trans ?_
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right ((le_of_eq (by ring)).trans B.top_room) (by positivity)

end Budget.Range

end Kpz.ThermalCurrent.Laurent.Powers
