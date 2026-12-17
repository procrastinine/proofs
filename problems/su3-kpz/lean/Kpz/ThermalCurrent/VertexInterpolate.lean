import Kpz.ThermalCurrent.VertexDivided

/-!
# Uniform interpolation when equal labels can coalesce

To combine two polynomials, remove one point for each subproblem,
choosing the two points to have different prescribed values. A
lower bound on the distance between such points is enough to bound
all coefficients, regardless of the distance between points having
the same value.
-/

noncomputable section
open Finset
namespace Kpz.ThermalCurrent.Sparse

def gradeCost (B : ℝ) (L : ℕ) := (4*(1+B))^L

theorem gradeCost_one {B : ℝ} (hb : 0 ≤ B) (L : ℕ) : 1 ≤ gradeCost B L :=
  one_le_pow₀ (by linarith)

namespace Interpolate

variable {x a b B : ℝ} {p q : ℕ → ℝ} {L : ℕ}

def value (L : ℕ) (p : ℕ → ℝ) (x : ℝ) := ∑ j ∈ range (L+1), p j * x^j

structure Controlled (B : ℝ) (L : ℕ) (p : ℕ → ℝ) : Prop where
  bound : ∀ j, |p j| ≤ gradeCost B L
  tail : ∀ j, L < j → p j = 0

def shift (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => p k

def factor (a : ℝ) (p : ℕ → ℝ) (k : ℕ) := shift p k - a * p k

theorem factor_value (hp : Controlled B L p) (a x : ℝ) :
    value (L+1) (factor a p) x = (x-a) * value L p x := by
  have h : value (L+1) p x = value L p x := by
    rw [value,value,sum_range_succ,hp.tail _ (by omega),zero_mul,add_zero]
  have h' : value (L+1) (shift p) x = x * value L p x := by
    rw [value,value,sum_range_succ',shift,zero_mul,add_zero,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [shift,pow_succ]
    ring
  conv_rhs => rw [sub_mul,← h',← h]
  simp only [value,factor,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

theorem factor_bound (hp : Controlled B L p) (ha : |a| ≤ B) (k : ℕ) :
    |factor a p k| ≤ (1+B)*gradeCost B L := by
  have hb := (abs_nonneg a).trans ha
  have hs : |shift p k| ≤ gradeCost B L := by
    cases k with
    | zero => rw [shift,abs_zero]; exact zero_le_one.trans (gradeCost_one hb L)
    | succ k => exact hp.bound k
  rw [factor,add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add hs ?_)
  rw [abs_mul]
  exact mul_le_mul ha (hp.bound _) (abs_nonneg _) hb

theorem factor_zero (hp : Controlled B L p) (a : ℝ) {k : ℕ} (hk : L+1 < k) :
    factor a p k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [factor,shift,hp.tail k (by omega),hp.tail _ (by omega),mul_zero,sub_zero]

def combine (a b : ℝ) (p q : ℕ → ℝ) (k : ℕ) :=
  (factor a p k - factor b q k)/(b-a)

theorem combine_value (hp : Controlled B L p) (hq : Controlled B L q) (a b x : ℝ) :
    value (L+1) (combine a b p q) x =
      ((x-a)*value L p x - (x-b)*value L q x)/(b-a) := by
  rw [← factor_value hp,← factor_value hq]
  simp only [value,combine,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib]

theorem combine_bound (hp : Controlled B L p) (hq : Controlled B L q)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hd : 1/2 ≤ |b-a|) :
    Controlled B (L+1) (combine a b p q) := by
  constructor
  · intro k
    rw [combine,abs_div,div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
    refine (abs_sub _ _).trans ((add_le_add (factor_bound hp ha k) (factor_bound hq hb k)).trans ?_)
    have hB := (abs_nonneg a).trans ha
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd
      (zero_le_one.trans (gradeCost_one hB (L+1))))
    unfold gradeCost
    rw [pow_succ]
    exact le_of_eq (by ring)
  · intro k hk
    rw [combine,factor_zero hp a hk,factor_zero hq b hk,sub_zero,zero_div]

end Interpolate
end Kpz.ThermalCurrent.Sparse
