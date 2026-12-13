module

public import Mbl.Heisenberg.Preparation.Profile

/-!
# Interpolation order and the total error in the spectral test
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

variable {u : ℝ} {r n : ℕ} {I M J : Finset ℤ}
    (P : CoreProblem u I M J) (h : Size u r J)

def order (n : ℕ) := 1000 * (degreeCost n + 1)

def trials (u : ℝ) (r : ℕ) := ⌈u^(256*r)⌉₊

lemma cost_sq (n : ℕ) : n * n ≤ degreeCost n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

lemma order_bound (hn : n ≤ 2^(r+1)) : order n ≤ 2^(3*r+16) := by
  have h₁ : 1 ≤ (2:ℕ)^(r+1) := one_le_pow₀ (by norm_num)
  have h₂ : degreeCost n ≤ 2^(3*r+5) := by
    have ht : 2*n+1 ≤ 2^(r+1+2) := by rw [pow_add]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul hn hn) ht).trans_eq
      (by rw [← pow_add,← pow_add]; congr 1; omega)
  have h₃ : 1 ≤ (2:ℕ)^(3*r+5) := one_le_pow₀ (by norm_num)
  rw [show 3*r+16 = 3*r+5+11 by omega,pow_add,order]
  omega

lemma power_budget (hn : n ≤ 2^(r+1)) : (256*r+4) * order n ≤ corePower r := by
  have hl : 256*r+4 ≤ 2^(r+9) := by
    rw [pow_add]
    have ht : r < 2^r := Nat.lt_two_pow_self
    omega
  refine (Nat.mul_le_mul hl (order_bound hn)).trans ?_
  rw [← pow_add,corePower]
  exact Nat.pow_le_pow_right (by decide) (by omega)

include h

lemma order_le (hn : n ≤ 2^(r+1)) : (order n:ℝ) ≤ u := by
  have hh := (Nat.le_mul_of_pos_left _ (by omega : 0 < 256*r+4)).trans (power_budget hn)
  exact (Nat.cast_le.mpr hh).trans h.power

lemma trials_pos : 0 < trials u r :=
  Nat.ceil_pos.mpr (pow_pos h.pos _)

lemma trials_bound : 5 * (trials u r:ℝ) ≤ u^(256*(r:ℤ)+2) := by
  have hp : 1 ≤ u^(256*r) := one_le_pow₀ h.one
  have hx := Nat.ceil_lt_add_one (zero_le_one.trans hp)
  have hn : u^(256*r) = u^(256*(r:ℤ)) := by rw [← zpow_natCast]; push_cast; rfl
  unfold trials
  refine le_trans ?_ (h.raise (by linarith [h.big] : 10 ≤ u)
    (by omega : 256*(r:ℤ) < 256*r+2))
  rw [← hn]
  linarith

omit h in
lemma pow_lift {a : ℝ} {i : ℤ} (ha : 0 ≤ a) (hb : a ≤ u^i) (m : ℕ) :
    a^m ≤ u^(i*(m:ℤ)) := by
  rw [zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ ha hb _

lemma interpolation_cost (hn : n ≤ 2^(r+1)) :
    (5 * (trials u r:ℝ))^(order n) * u^(-(corePower r:ℤ)) ≤
      u^(-1000*(degreeCost n:ℤ)-2) := by
  refine h.mult (h.zpos _).le (pow_lift (by positivity) (trials_bound h) _) le_rfl ?_
  have hh : (256*(r:ℤ)+4) * order n ≤ (corePower r:ℤ) := by exact_mod_cast power_budget hn
  rw [add_mul] at hh ⊢
  have ht : (order n:ℤ) = 1000*((degreeCost n:ℤ)+1) := by rw [order]; push_cast; rfl
  omega

include P in
lemma test_cost (hn : n ≤ 2^(r+1)) :
    ((n:ℝ)*n * (10*(dim (Config I))^2))^(n*n) ≤ u^(5*((n*n : ℕ):ℤ)) := by
  have hh : (n:ℝ) ≤ u := by
    have ht : n ≤ corePower r :=
      hn.trans (Nat.pow_le_pow_right (by decide) (by omega : r+1 ≤ 12*r+50))
    exact (Nat.cast_le.mpr ht).trans h.power
  have hh' := hh.trans_eq (zpow_one u).symm
  have hc := (h.dim_le P.left_subset).trans_eq (zpow_one u).symm
  have hm : (10:ℝ) * dim (Config I)^2 ≤ u^(3:ℤ) := by
    rw [sq]
    refine (mul_le_mul_of_nonneg_left
      (h.mult (by unfold dim; positivity) hc hc (by decide : (1:ℤ)+1 ≤ 2))
      (by norm_num : (0:ℝ) ≤ 10)).trans (h.raise (by linarith [h.big]) (by decide))
  exact pow_lift (by unfold dim; positivity) (h.mult (by unfold dim; positivity)
    (h.mult (by positivity) hh' hh' (by decide : (1:ℤ)+1 ≤ 2)) hm (by decide)) _

include P in
lemma analytic_cost (hn : n ≤ 2^(r+1)) :
    (8/u^(32:ℤ))^(order n) * ((n:ℝ)*n * (10*(dim (Config I))^2))^(n*n) ≤
      u^(-1000*(degreeCost n:ℤ)-2) := by
  have h₁ : 8/u^(32:ℤ) ≤ u^(-31:ℤ) := by
    rw [div_le_iff₀ (h.zpos _),← zpow_add₀ h.pos.ne',show (-31:ℤ)+32=1 by decide,zpow_one]
    linarith [h.big]
  refine h.mult (by unfold dim; positivity) (pow_lift (div_nonneg (by norm_num)
    (h.zpos _).le) h₁ _) (P.test_cost h hn) ?_
  have ht : (order n:ℤ) = 1000*((degreeCost n:ℤ)+1) := by rw [order]; push_cast; rfl
  have hs := cost_sq n
  omega

include P in
lemma cost (hn : n ≤ 2^(r+1)) :
    (5 * (trials u r:ℝ))^(order n) * u^(-(corePower r:ℤ)) +
    (8/u^(32:ℤ))^(order n) * ((n:ℝ)*n * (10*(dim (Config I))^2))^(n*n) <
      (u^(-1000:ℤ))^(degreeCost n) := by
  rw [← zpow_natCast (u^(-1000:ℤ)),← zpow_mul]
  exact (h.add (interpolation_cost h hn) (P.analytic_cost h hn)).trans_lt (h.zlt (by omega))

end CoreProblem

end Rotation

end Mbl.Heisenberg
