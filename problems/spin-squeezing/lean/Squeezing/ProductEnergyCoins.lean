module

public import Squeezing.BinomialMoment

@[expose] public section

/-!
# Centered sums of independent two-valued variables

When one Bernoulli variable is resampled, centering its contribution
produces a difference of two odd powers. The difference is controlled
by their even neighbors. This gives all even moments at once, allowing
a different bias and an arbitrary signed coefficient at every site.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open Exchange Finset

variable {N : ℕ}

def coin (p : ℝ) (b : Bool) := if b then p else 1-p
def centered (p : ℝ) (b : Bool) := if b then 1-p else -p

theorem coin_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    0 ≤ coin p b := by
  cases b
  · exact sub_nonneg.mpr hp.2
  exact hp.1

theorem coin_total (p : Fin N → ℝ) :
    (∑ x : Config N, ∏ i, coin (p i) (x i)) = 1 := by
  have he (i : Fin N) : ∑ b, coin (p i) b = 1 := by simp [coin]
  rw [←Fintype.prod_sum (fun i b => coin (p i) b)]
  simp only [he,prod_const_one]

theorem scaled_difference (k : ℕ) (x y a : ℝ) (h : x-y = a) :
    a*(x^(2*k+1)-y^(2*k+1)) ≤
      (2*(k:ℝ)+1)/2 * a^2 * (x^(2*k)+y^(2*k)) := by
  by_cases ha : a = 0
  · rw [ha,zero_mul,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul]
  have hd := BinomialMoment.odd_difference k (x/a) (y/a) (by
    rw [←sub_div,h,div_self ha])
  have hn : 0 ≤ 2*a^2*a^(2*k) := mul_nonneg (by positivity) (Even.pow_nonneg
    (even_two_mul k) a)
  have he := mul_le_mul_of_nonneg_left hd hn
  conv_lhs =>
    rw [←mul_div_cancel₀ x ha,←mul_div_cancel₀ y ha]
  conv_rhs =>
    rw [←mul_div_cancel₀ x ha,←mul_div_cancel₀ y ha]
  simp only [mul_pow,pow_succ] at he ⊢
  linarith only [he]

theorem coin_step (k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (x y a : ℝ)
    (h : x-y = a) :
    coin p true * (a*centered p true) * x^(2*k+1) +
      coin p false * (a*centered p false) * y^(2*k+1) ≤
      (2*(k:ℝ)+1)/2 * a^2 * (coin p true * x^(2*k) + coin p false * y^(2*k)) := by
  have h₀ : 0 ≤ p := hp.1
  have h₁ : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have hx : p*(1-p)*x^(2*k) ≤ p*x^(2*k) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₀ (sub_le_self _ h₀))
      ((even_two_mul k).pow_nonneg _)
  have hy : p*(1-p)*y^(2*k) ≤ (1-p)*y^(2*k) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h₁ hp.2) ((even_two_mul k).pow_nonneg _)
  simp only [coin,centered,Bool.false_eq_true,↓reduceIte]
  linarith only [mul_le_mul_of_nonneg_left (scaled_difference k x y a h) (mul_nonneg h₀ h₁),
    mul_le_mul_of_nonneg_left (add_le_add hx hy)
      (show 0 ≤ (2*(k:ℝ)+1)/2 * a^2 by positivity)]

def massCoin (p : Fin N → ℝ) (x : Config N) := ∏ i, coin (p i) (x i)

def fluctuation (p a : Fin N → ℝ) (x : Config N) :=
  ∑ i, a i*centered (p i) (x i)

theorem weighted_step (p a : Fin (N+1) → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) (i : Fin (N+1)) :
    ∑ x : Config (N+1), massCoin p x * (a i*centered (p i) (x i)) *
      (fluctuation p a x)^(2*k+1) ≤
    (2*(k:ℝ)+1)/2 * (a i)^2 *
      ∑ x : Config (N+1), massCoin p x * (fluctuation p a x)^(2*k) := by
  let T := Fin.insertNthEquiv (fun _ : Fin (N+1) => Bool) i
  let P (x : Config N) := ∏ j, coin (p (i.succAbove j)) (x j)
  have hP (x : Config N) : 0 ≤ P x := prod_nonneg fun j _ => coin_nonneg (hp _) _
  have hm (b : Bool) (x : Config N) :
      massCoin p (T (b,x)) = P x * coin (p i) b := by
    rw [massCoin,Fin.prod_univ_succAbove _ i]
    simp [P,T,mul_comm]
  have hd (x : Config N) : fluctuation p a (T (true,x)) - fluctuation p a (T (false,x)) =
      a i := by
    rw [fluctuation,fluctuation,Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ i]
    simp [T,centered]
    ring
  have he (b : Bool) (x : Config N) : T (b,x) i = b := by simp [T]
  rw [←T.sum_comp (fun x => massCoin p x * (a i*centered (p i) (x i)) *
        (fluctuation p a x)^(2*k+1)),
    ←T.sum_comp (fun x => massCoin p x * (fluctuation p a x)^(2*k)),
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,
    ←sum_add_distrib,←sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [hm,hm,he,he]
  linarith only [mul_le_mul_of_nonneg_left (coin_step k (hp i) _ _ _ (hd x)) (hP x)]

theorem weighted_recurrence (p a : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) :
    ∑ x : Config N, massCoin p x * (fluctuation p a x)^(2*(k+1)) ≤
      (2*(k:ℝ)+1)/2 * (∑ i, (a i)^2) *
        ∑ x : Config N, massCoin p x * (fluctuation p a x)^(2*k) := by
  cases N with
  | zero => simp [fluctuation]
  | succ n =>
    have hh := sum_le_sum (s:=univ) fun i _ => weighted_step p a hp k i
    rw [sum_comm,←sum_mul,←mul_sum] at hh
    apply le_trans _ hh
    refine sum_le_sum fun x _ => ?_
    rw [←sum_mul,←mul_sum,show 2*(k+1) = 2*k+1+1 by omega,pow_succ' _ (2*k+1),
      ←mul_assoc]
    exact le_rfl

theorem weighted_even (p a : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) :
    (∑ x : Config N, (∏ i, coin (p i) (x i)) * (∑ i, a i*centered (p i) (x i))^(2*k)) ≤
      BinomialMoment.C k * (2*∑ i, (a i)^2)^k := by
  induction k with
  | zero => simp [BinomialMoment.C,coin_total]
  | succ k ih =>
    apply (weighted_recurrence p a hp k).trans
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [BinomialMoment.C,pow_succ (2*∑ i, (a i)^2)]
    exact le_of_eq (by ring)

theorem comparison_even (a : Fin N → ℝ) (k : ℕ) :
    (∑ x : Config N, (∏ i, coin (1/3) (x i)) * (∑ i, a i*(if x i then (2:ℝ) else -1))^(2*k)) ≤
      BinomialMoment.C k * (18*∑ i, (a i)^2)^k := by
  have hh := weighted_even (fun _ => 1/3) (fun i => 3*a i) (by intro i; constructor <;> norm_num) k
  have he (i : Fin N) (b : Bool) :
      3*a i*centered (1/3) b = a i*(if b then (2:ℝ) else -1) := by
    cases b <;> norm_num [centered] <;> ring
  simp_rw [he,mul_pow (3:ℝ) _ 2,←mul_sum,←mul_assoc (2:ℝ)] at hh
  rw [show 2*(3:ℝ)^2=18 by norm_num] at hh
  exact hh

end Squeezing.ProductEnergy
