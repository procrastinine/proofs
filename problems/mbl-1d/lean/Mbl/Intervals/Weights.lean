module

public import Mbl.Intervals.Avoidance
public import Mbl.Intervals.Geometry

/-!
# Summable weights for the long-interval tests

Write T for pA. For a failure on k cells the exterior upper bound is
exp(−16T−4Bk), while the conditional allowance after avoiding other
events is exp(−10T−2Bk). The following estimates allow the number of
tests at a given scale to grow linearly in that scale.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals



open Finset

/-- Grouped exterior failure bound. -/
def cap (T B : ℝ) (k : ℕ) := Real.exp (-16*T-4*B*k)

/-- Conditional allowance in the avoidance induction. -/
def weight (T B : ℝ) (k : ℕ) := Real.exp (-10*T-2*B*k)

/-- Upper bound on the negative logarithm of the retained fraction. -/
def cost (T B : ℝ) (k : ℕ) := 2 * weight T B k

variable {T B : ℝ}

lemma weight_retained (hT : 1 ≤ T) (hB : 1 ≤ B) (k : ℕ) :
    Real.exp (-cost T B k) ≤ 1 - weight T B k := by
  let a := weight T B k
  have hs : a ≤ 1/2 := by
    have hh : 2 ≤ Real.exp (10*T+2*B*k) := by
      linarith [Real.add_one_le_exp (10*T+2*B*k), mul_nonneg
        (zero_le_one.trans hB) (Nat.cast_nonneg (α := ℝ) k)]
    unfold a weight
    rw [show -10*T-2*B*k = -(10*T+2*B*k) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh
  have ha : 0 ≤ a := (Real.exp_pos _).le
  change Real.exp (-(2*a)) ≤ 1-a
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (2*a),
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a)) (by linarith : 0 ≤ 1-a)]

lemma unit_sum (hB : 1 ≤ B) (t : Finset ℕ) (ht : 0 ∉ t) :
    ∑ k ∈ t, Real.exp (-B*k) ≤ 1 := by
  have h₁ : Real.exp (-B) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp B])
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-B)).le
    (by linarith : Real.exp (-B) < 1)
  have hh := hs.sum_le_tsum (insert 0 t) (fun _ _ => by positivity)
  rw [sum_insert ht,pow_zero,tsum_geometric_of_lt_one (Real.exp_pos _).le
    (by linarith : Real.exp (-B) < 1)] at hh
  have hp : (1-Real.exp (-B))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-Real.exp (-B))]
    linarith
  simp_rw [mul_comm (-B),Real.exp_nat_mul]
  linarith

lemma single_scale (T : ℝ) (hB : 1 ≤ B) (k : ℕ) :
    (k : ℝ) * cost T B k ≤ 2 * Real.exp (-10*T) * Real.exp (-B*k) := by
  have hk : (k : ℝ) ≤ Real.exp (B*k) :=
    le_trans (le_mul_of_one_le_left (by positivity) hB)
      (by linarith [Real.add_one_le_exp (B*k)])
  refine (mul_le_mul_of_nonneg_right hk (by unfold cost weight; positivity)).trans_eq ?_
  unfold cost weight
  rw [← mul_assoc,mul_comm _ (2 : ℝ),mul_assoc,← Real.exp_add,
    mul_assoc (2 : ℝ) (Real.exp _),← Real.exp_add]
  congr 2
  ring

/-- The cost of all tests in any family with at most D k tests
of each positive length k is at most 2D exp(−10T). -/
theorem total_cost {I : Type*} (w : I → ℕ) (t : Finset I)
    (T : ℝ) (hB : 1 ≤ B) (hw : ∀ i, 1 ≤ w i) (D : ℕ)
    (hd : ∀ k : ℕ, 1 ≤ k → (t.filter (fun i => w i = k)).card ≤ D*k) :
    ∑ i ∈ t, cost T B (w i) ≤ 2 * D * Real.exp (-10*T) := by
  let L := t.image w
  have hL (k : ℕ) (hk : k ∈ L) : 1 ≤ k := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact hw i
  have h₀ : 0 ∉ L := fun hh => Nat.not_succ_le_zero _ (hL _ hh)
  have he (k : ℕ) (hk : k ∈ L) :
      ∑ i ∈ t with w i = k, cost T B (w i) ≤
        (2 * D * Real.exp (-10*T)) * Real.exp (-B*k) := by
    let U := t.filter (fun i => w i = k)
    have hz : ∑ i ∈ U, cost T B (w i) = U.card * cost T B k := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [hz]
    have hh : (U.card : ℝ) ≤ D*(k : ℝ) := by exact_mod_cast hd k (hL k hk)
    refine (mul_le_mul_of_nonneg_right hh (by unfold cost weight; positivity)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (single_scale T hB k)
      (Nat.cast_nonneg D)).trans_eq (by ring)
  have hf : ∀ i ∈ t, w i ∈ L := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hf]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (unit_sum hB _ h₀)

end Mbl.Intervals
