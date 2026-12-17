import Kpz.ThermalCurrent.VertexLaurentWaveScale

/-!
# Uniform constants for the finite Gibbs recursion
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


/-- All constants here are fixed before the spatial frequency, the radius
of the local approximation, and the length of the wave are chosen. -/
structure Budget (η : Bond d) (β : ℝ) where
  gate : ℝ
  raw : ℝ
  leak : ℝ
  top : ℝ
  coeff : ℝ
  gate_pos : 0 < gate
  raw_pos : 0 < raw
  leak_one : 1 ≤ leak
  top_room : imagCost β η 1 * raw + 2 ≤ top
  coeff_one : 1 ≤ coeff
  coeff_big : sliceCost η β 1 2 * top ≤ coeff
  projection : StackLeakage η β 1 2 leak

lemma budget_exists (η : Bond d) (β : ℝ) (hH : 0 < H) (hQ : 0 < Q) (x : ℝ) :
    ∃ B : Budget η β, B.gate = H ∧ B.raw = Q ∧ x ≤ B.top ∧ x ≤ B.coeff := by
  obtain ⟨C,hc,ht⟩ := stack_leakage η β 1 (q:=2) le_rfl
  let V := max (imagCost β η 1 * Q + 2) x
  let D := max (sliceCost η β 1 2 * V) (max x 1)
  exact ⟨⟨H,Q,C,V,D,hH,hQ,hc,le_max_left _ _,le_max_of_le_right (le_max_right _ _),
    le_max_left _ _,ht⟩,rfl,rfl,le_max_right _ _,le_max_of_le_right (le_max_left _ _)⟩

namespace Budget

variable (B : Budget η β)

def dual (r : ℕ) := B.coeff * (1/2)^r

def cost :=
  (B.leak + B.leak * (1 + (B.gate * B.top + B.top))) * splitCost η β 1 ^ 2 + 1

def amount (a M i r : ℕ) := i * (B.cost * slack a M r * 2)

def spent (i r : ℕ) := i * (B.gate / r)

lemma top_pos : 0 < B.top :=
  lt_of_lt_of_le (by have := B.raw_pos; have := imagCost_pos β η 1; positivity) B.top_room

lemma dual_nonneg (r : ℕ) : 0 ≤ B.dual r :=
  mul_nonneg (zero_le_one.trans B.coeff_one) (by positivity)

lemma cost_pos : 0 < B.cost := by
  have hl := zero_lt_one.trans_le B.leak_one
  have hh := B.gate_pos
  have hv := B.top_pos
  unfold cost
  positivity

lemma amount_nonneg (a M i r : ℕ) : 0 ≤ B.amount a M i r := by
  have ht := B.cost_pos
  have hs := slack_nonneg a M r
  unfold amount
  positivity

lemma amount_succ (a M i r : ℕ) : B.amount a M (i+1) r =
    B.amount a M i r + B.cost * slack a M r + B.cost * slack a M r := by
  unfold amount
  push_cast
  ring

/-- Conditions used uniformly over all the stacks of the product. -/
structure Range (a M r J : ℕ) : Prop where
  radius : 1 < r
  ends : M * B.gate ≤ r
  errors : M * (B.cost * 2) ≤ r
  decay : B.dual r ≤ slack a M r
  length : J * ((B.leak * B.dual r + B.dual r) * (B.top+B.top)) ≤ (slack a M r)^2
  transfer : J * B.dual r ≤ slack a M r

lemma exp_absorb (n : ℕ) (C : ℝ) :
    ∀ᶠ r : ℕ in atTop, C * (1/2)^r * (r:ℝ)^n ≤ 1 := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one n
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have he := ((hh.const_mul C).eventually (gt_mem_nhds
    (show C * 0 < 1 by simp)))
  filter_upwards [he] with r hr
  exact le_of_eq_of_le (by ring) hr.le

lemma ranges (a M p : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ J ≤ r^p, B.Range a M r J := by
  let k := exponent a M + 1
  let t := (B.leak * B.coeff + B.coeff) * (B.top + B.top)
  filter_upwards [eventually_gt_atTop 1,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (M * B.gate)), tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (M * (B.cost*2))),exp_absorb k B.coeff,
      exp_absorb (p+k*2) t,exp_absorb (p+k) B.coeff] with r hr he hc hd ht hf
  have hp : 0 < (r:ℝ) := by positivity
  intro J hj
  have hw : (J:ℝ) ≤ (r:ℝ)^p := by exact_mod_cast hj
  have hb := B.dual_nonneg r
  have hl := B.leak_one
  have hv := B.top_pos
  refine ⟨hr,he,hc,(le_div_iff₀ (by positivity : 0 < (r:ℝ)^k)).mpr hd,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hw (by have h := zero_lt_one.trans_le hl; positivity)).trans ?_
    rw [slack,div_pow,one_pow,le_div_iff₀ (by positivity),← pow_mul]
    rw [pow_add] at ht
    unfold t at ht
    unfold dual
    exact le_of_eq_of_le (by dsimp [k];ring) ht
  refine (mul_le_mul_of_nonneg_right hw hb).trans ?_
  rw [slack,le_div_iff₀ (by positivity)]
  rw [pow_add] at hf
  unfold dual
  exact le_of_eq_of_le (by dsimp [k];ring) hf

end Budget

end Kpz.ThermalCurrent.Laurent.Powers
