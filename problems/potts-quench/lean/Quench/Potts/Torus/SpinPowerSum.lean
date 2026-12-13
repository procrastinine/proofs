module

public import Quench.Potts.Torus.SpinPoint
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Summing a pointwise power over one periodic coordinate

For an exponent between one and two the average over space loses
one power of the remaining time separation. The argument keeps
the lattice contact by adding one before taking the inverse.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real

variable {x a u : ℝ} {t n N : ℕ}

theorem loss_step (hx : 0 < x) (ha : 0 < a) (ha' : a ≤ 1) :
    a * (x+1)^(-(a+1)) ≤ x^(-a) - (x+1)^(-a) := by
  have he := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ -(x+1)⁻¹ from neg_le_neg (inv_le_one_of_one_le₀ (by linarith))) ha.le ha'
  have hp : 0 < x+1 := by positivity
  rw [show 1 + -(x+1)⁻¹ = x/(x+1) by field_simp;ring,Real.div_rpow hx.le hp.le] at he
  have hq := mul_le_mul_of_nonneg_left he (show 0 ≤ x^(-a) by positivity)
  rw [← mul_div_assoc,Real.rpow_neg hx.le,inv_mul_cancel₀ (by positivity),one_div] at hq
  rw [Real.rpow_neg hp.le, Real.rpow_neg hp.le, Real.rpow_add hp,Real.rpow_one,mul_inv,
    Real.rpow_neg hx.le]
  have h₂ := mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (rpow_le_rpow hx.le (by linarith : x ≤ x+1) ha.le))
      (show 0 ≤ a * (x+1)⁻¹ by positivity)
  linarith

theorem loss_sum (hx : 0 < x) (hu : 1 < u) (hu' : u ≤ 2) (n : ℕ) :
    (∑ i : Fin n, (x + i.val + 1)^(-u)) ≤ x^(-(u-1)) / (u-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (x+(k:ℝ)+1)^(-u)),
    le_div_iff₀ (sub_pos.mpr hu),mul_comm,Finset.mul_sum]
  let V (k : ℕ) := (x + (k:ℝ))^(-(u-1))
  have he (k : ℕ) :
      (u-1) * (x + k + 1)^(-u) ≤ V k - V (k+1) := by
    have h := loss_step (show 0 < x+(k:ℝ) by positivity) (sub_pos.mpr hu) (by linarith)
    rw [show u-1+1 = u by ring] at h
    simpa only [V,Nat.cast_add,Nat.cast_one,← add_assoc] using h
  refine (sum_le_sum (fun k _ => he k)).trans ?_
  rw [Finset.sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ V n by unfold V;positivity)).trans_eq
    (by simp [V])

theorem span_sum [NeZero n] {F : ℕ → ℝ} (hf : Antitone F) (hp : ∀ i, 0 ≤ F i) :
    (∑ p : Fin n, F (span p)) ≤ 2 * ∑ p : Fin n, F p.val := by
  have he (p : Fin n) : F (span p) ≤ F p.val + F p.rev.val := by
    rcases le_total p.val (n-p.val) with h|h
    · rw [span,min_eq_left h]
      exact le_add_of_nonneg_right (hp _)
    rw [span,min_eq_right h]
    exact (hf (show p.rev.val ≤ n-p.val by rw [Fin.val_rev];omega)).trans
      (le_add_of_nonneg_left (hp _))
  refine (sum_le_sum fun p _ => he p).trans_eq ?_
  rw [sum_add_distrib,two_mul]
  exact congrArg ((∑ p : Fin n, F p.val) + ·)
    (Equiv.sum_comp Fin.revPerm (fun p : Fin n => F p.val))

def powerSumCost (u : ℝ) := 2 * 2^u / (u-1)

theorem powerSumCost_pos (hu : 1 < u) : 0 < powerSumCost u :=
  div_pos (by positivity) (sub_pos.mpr hu)

theorem space_sum [NeZero n] (hu : 1 < u) (hu' : u ≤ 2) (hN : 0 < N) (t : ℕ) :
    (∑ p : Fin n, ((N:ℝ)/(max t (span p)+1:ℕ))^u) ≤
      powerSumCost u * N * ((N:ℝ)/(t+1:ℕ))^(u-1) := by
  let F (k : ℕ) := ((N:ℝ)/(max t k+1:ℕ))^u
  have hf : Antitone F := by
    intro a b hab
    unfold F
    have hu₀ : 0 ≤ u := by linarith
    gcongr
  have hp (k) : 0 ≤ F k := by unfold F;positivity
  refine (span_sum (n := n) hf hp).trans ?_
  let T := (↑(t+1:ℕ) : ℝ)
  have ht : 0 < T := by unfold T; positivity
  have he (p : Fin n) : F p.val ≤
      (2*(N:ℝ))^u * (T+p.val+1)^(-u) := by
    rw [rpow_neg (by positivity),← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity)]
    refine rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (2:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold T
    exact_mod_cast (show t+1+p.val+1 ≤ 2*(max t p.val+1) by omega)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => he p) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (loss_sum ht hu hu' n) (show 0 ≤ (2*(N:ℝ))^u by positivity))
    (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  change _ = powerSumCost u * N * ((N:ℝ)/T)^(u-1)
  rw [powerSumCost,Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow
    (by positivity) ht.le,Real.rpow_sub_one (by positivity),rpow_neg ht.le]
  field_simp

end Quench.Potts.SpinTorus
