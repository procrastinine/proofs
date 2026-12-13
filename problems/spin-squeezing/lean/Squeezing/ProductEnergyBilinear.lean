module

public import Squeezing.ProductEnergyCoins
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# Frobenius control for two independent arrays

Condition on one configuration and apply the weighted coin estimate
to the other. Convexity with weights proportional to the squared row
norms keeps the Frobenius norm in the second application of that
estimate. No symmetry, rank bound or restriction on the signs of the
coefficients is needed.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open Exchange Finset

variable {N M : ℕ}

namespace TwoPoint

def weight (x : Config N) := ∏ i, coin (1/3) (x i)
def value (x : Config N) (i : Fin N) := if x i then (2:ℝ) else -1

theorem weight_nonneg (x : Config N) : 0 ≤ weight x :=
  prod_nonneg fun _ _ => coin_nonneg (by constructor <;> norm_num) _

theorem weight_total (N : ℕ) : ∑ x : Config N, weight x = 1 :=
  coin_total (fun _ => 1/3)

theorem value_abs (x : Config N) (i : Fin N) : |value x i| ≤ 2 := by
  unfold value
  split <;> norm_num

theorem normal_bound (k : ℕ) : BinomialMoment.C k ≤ ((k:ℝ)/2)^k := by
  induction k with
  | zero => norm_num [BinomialMoment.C]
  | succ k ih =>
    rw [BinomialMoment.C,pow_succ',Nat.cast_add,Nat.cast_one]
    exact mul_le_mul (by linarith) (ih.trans (pow_le_pow_left₀ (by positivity)
      (by linarith) _)) (BinomialMoment.C_pos k).le (by positivity)

theorem linear_even (a : Fin M → ℝ) (k : ℕ) :
    ∑ y : Config M, weight y * (∑ i, a i*value y i)^(2*k) ≤
      (9*(k:ℝ))^k * (∑ i, (a i)^2)^k := by
  apply (comparison_even a k).trans
  apply le_trans (mul_le_mul_of_nonneg_right (normal_bound k) (by positivity))
  rw [←mul_pow,←mul_pow]
  exact le_of_eq (by congr 1; ring)

theorem aggregate {ι α : Type*} [Fintype ι] [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (f : ι → α → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, v i = 0 → ∀ x, f i x = 0)
    (k : ℕ) (hk : 0 < k) (C : ℝ) (hc : 0 ≤ C)
    (he : ∀ i, ∑ x, w x * (f i x)^k ≤ C * (v i)^k) :
    ∑ x, w x * (∑ i, f i x)^k ≤ C * (∑ i, v i)^k := by
  let V := ∑ i, v i
  have hn : 0 ≤ V := sum_nonneg fun i _ => hv i
  obtain h|h := hn.eq_or_lt
  · have hu (i : ι) : v i = 0 :=
      le_antisymm ((single_le_sum (f:=v) (fun j _ => hv j)
        (mem_univ i)).trans_eq h.symm) (hv i)
    simp only [hz _ (hu _),sum_const_zero,zero_pow hk.ne',mul_zero]
    exact mul_nonneg hc (pow_nonneg hn _)
  let p := fun i => v i/V
  have hp i : 0 ≤ p i := div_nonneg (hv i) hn
  have hs : ∑ i, p i = 1 := by unfold p; rw [←sum_div,div_self h.ne']
  have id (i : ι) (x : α) : p i * (f i x / p i) = f i x := by
    by_cases hi : v i = 0
    · rw [hz i hi x,zero_div,mul_zero]
    exact mul_div_cancel₀ _ (div_ne_zero hi h.ne')
  have hj (x : α) : (∑ i, f i x)^k ≤ ∑ i, p i * (f i x / p i)^k := by
    have ht := Real.pow_arith_mean_le_arith_mean_pow univ p (fun i => f i x / p i)
      (fun i _ => hp i) hs (fun i _ => div_nonneg (hf i x) (hp i)) k
    simp_rw [id] at ht
    exact ht
  have hrow (i : ι) : ∑ x, w x * (f i x / p i)^k ≤ C * V^k := by
    by_cases hi : v i = 0
    · simp only [hz i hi,zero_div,zero_pow hk.ne',mul_zero,sum_const_zero]
      exact mul_nonneg hc (pow_nonneg hn _)
    have ht : 0 < p i := div_pos (lt_of_le_of_ne (hv i) (Ne.symm hi)) h
    simp only [div_pow,←mul_div_assoc,←sum_div]
    apply (div_le_iff₀ (pow_pos ht _)).mpr
    rw [mul_assoc,←mul_pow,mul_div_cancel₀ _ h.ne']
    exact he i
  apply le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hj x) (hw x))
  simp_rw [Finset.mul_sum,mul_left_comm (w _) (p _)]
  rw [sum_comm]
  simp_rw [←Finset.mul_sum]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp i)).trans_eq
    (by rw [←sum_mul,hs,one_mul])

def rowSq (W : Fin N → Fin M → ℝ) (i : Fin N) := ∑ j, (W i j)^2

def component (W : Fin N → Fin M → ℝ) (i : Fin N) (y : Config M) :=
  ∑ j, W i j * value y j

theorem component_even (W : Fin N → Fin M → ℝ) (k : ℕ) :
    ∑ y : Config M, weight y * (∑ i, (component W i y)^2)^k ≤
      (9*(k:ℝ))^k * (∑ i, rowSq W i)^k := by
  by_cases hk : k = 0
  · simp [hk,weight_total]
  refine aggregate weight weight_nonneg (fun i y => (component W i y)^2) (fun _ _ => sq_nonneg _)
    (rowSq W) (fun _ => by unfold rowSq; positivity) ?_ k (Nat.pos_of_ne_zero hk)
    _ (by positivity) ?_
  · intro i hi y
    have hh (j : Fin M) : W i j = 0 := by
      have h : (W i j)^2 ≤ 0 := (single_le_sum (f:=fun j => (W i j)^2)
        (fun j _ => sq_nonneg _) (mem_univ j)).trans_eq hi
      nlinarith only [h]
    simp [component,hh]
  intro i
  simp_rw [←pow_mul]
  exact linear_even (W i) k

def bilinear (W : Fin N → Fin M → ℝ) (x : Config N) (y : Config M) :=
  ∑ i, ∑ j, W i j * value x i * value y j

theorem bilinear_even (W : Fin N → Fin M → ℝ) (k : ℕ) :
    (∑ x : Config N, ∑ y : Config M, weight x * weight y * (bilinear W x y)^(2*k)) ≤
      (9*(k:ℝ)*Real.sqrt (∑ i, ∑ j, (W i j)^2))^(2*k) := by
  have hu (x : Config N) (y : Config M) :
      bilinear W x y = ∑ i, component W i y * value x i := by
    unfold bilinear component
    simp_rw [sum_mul,mul_right_comm (W _ _) (value x _)]
  rw [sum_comm]
  simp_rw [hu,mul_comm (weight (_ : Config N)) (weight (_ : Config M)),
    mul_assoc (weight (_ : Config M)) (weight (_ : Config N)),←Finset.mul_sum]
  apply le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (linear_even (fun i => component W i y) k) (weight_nonneg y))
  simp_rw [mul_left_comm (weight _) ((9*(k:ℝ))^k),←Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (component_even W k) (by positivity))
  rw [pow_mul,mul_pow _ _ 2,Real.sq_sqrt (by positivity),
    ←mul_assoc,←mul_pow,←mul_pow,pow_two]
  exact le_rfl

end TwoPoint
end Squeezing.ProductEnergy
