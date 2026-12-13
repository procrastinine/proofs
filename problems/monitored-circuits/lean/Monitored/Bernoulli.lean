module

public import Monitored.Slices

/-!
# Uniform subsets and independent flags

Mixing uniform subsets with binomial weights gives exactly the
independent law. We keep the ground set explicit so that the same
identity applies after deleting one or two bonds.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

variable {n : ℕ} {P : Dist}

theorem Law.atomic (h : Law P n) (f : ℕ → ℝ) :
    P f = ∑ j ∈ range (n+1), P (point j) * f j := by
  have ha : P f = P (∑ j ∈ range (n+1), f j • point j) := by
    refine h.congr fun k hk => ?_
    rw [Finset.sum_apply, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · simp [point]
    · intro j _ hj
      simp [point, Ne.symm hj]
  rw [ha, map_sum]
  simp [map_smul, mul_comm]

theorem bin_weight (p : ℝ) (n j : ℕ) (hj : j ≤ n) :
    bin p n (point j) = n.choose j * p^j * (1-p)^(n-j) := by
  induction n generalizing j with
  | zero =>
    have he : j = 0 := by omega
    simp [he, point]
  | succ n ih =>
    cases j with
    | zero =>
      have he : diff (point 0) = -point 0 := by ext k; simp [diff, point]
      rw [bin_step, he, map_neg, ih 0 (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, pow_succ]
      ring
    | succ j =>
      have he₁ : value * point (j+1) = (j+1:ℝ) • point (j+1) := by
        ext k
        by_cases h : k = j+1 <;> simp [value, point, h]
      have he₂ : shift (point (j+1)) = point j := by ext; simp [shift, point]
      have hw := bin_success p n (point (j+1))
      rw [he₁, map_smul, smul_eq_mul, he₂, ih j (by omega)] at hw
      have he : (n+1:ℝ) * (n.choose j:ℝ) =
          ((n+1).choose (j+1) : ℝ) * (j+1:ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq n j
      apply mul_left_cancel₀ (by positivity : (j+1:ℝ) ≠ 0)
      rw [hw, Nat.succ_sub_succ, pow_succ]
      linear_combination (p^j * p * (1-p)^(n-j)) * he

variable {E : Type*} {s : Finset E} {p : ℝ}

def independent (s : Finset E) (p : ℝ) (f : Finset E → ℝ) :=
  ∑ t ∈ s.powerset, p^t.card * (1-p)^(s.card-t.card) * f t

theorem independent_mix (s : Finset E) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset E → ℝ) :
    independent s p f = bin p s.card (level s f) := by
  rw [independent, sum_powerset, (bin_law hp hp' s.card).atomic]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ s.card := Nat.le_of_lt_succ (mem_range.mp hk)
  have ha : 0 < (s.card.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk'
  rw [bin_weight _ _ _ hk', level]
  have he : (s.card.choose k:ℝ) * p^k * (1-p)^(s.card-k) *
      ((∑ t ∈ s.powersetCard k, f t) / (s.card.choose k:ℝ)) =
      p^k * (1-p)^(s.card-k) * ∑ t ∈ s.powersetCard k, f t := by field_simp
  rw [he, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_powersetCard.mp ht).2]

theorem independent_const (s : Finset E) (hp : 0 ≤ p) (hp' : p ≤ 1) (a : ℝ) :
    independent s p (fun _ => a) = a := by
  rw [independent_mix s hp hp']
  have h := bin_law hp hp' s.card
  refine Eq.trans (h.congr (g := fun _ => a) ?_) (h.const _)
  intro k hk
  have ha : 0 < (s.card.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [level, sum_const, nsmul_eq_mul, card_powersetCard]
  field_simp

theorem independent_scaled (hs : s.card = n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (g : ℕ → ℝ) (f : Finset E → ℝ) :
    independent s p (fun t => g t.card * f t) =
    ∑ j ∈ range (n+1), bin p n (point j) * (g j * level s f j) := by
  rw [independent_mix s hp hp', hs, (bin_law hp hp' n).atomic]
  refine sum_congr rfl fun j _ => congrArg (bin p n (point j) * ·) ?_
  rw [level, level, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_powersetCard.mp ht).2]

theorem independent_sub (s : Finset E) (p : ℝ) (f g : Finset E → ℝ) :
    independent s p (fun t => f t - g t) = independent s p f - independent s p g := by
  simp [independent, mul_sub, sum_sub_distrib]

theorem independent_mul (s : Finset E) (p a : ℝ) (f : Finset E → ℝ) :
    independent s p (fun t => a * f t) = a * independent s p f := by
  simp [independent, mul_sum, mul_left_comm]

theorem independent_add (s : Finset E) [DecidableEq E] (e : E) (he : e ∉ s)
    (p : ℝ) (f : Finset E → ℝ) :
    independent (insert e s) p f =
    (1-p)*independent s p f + p*independent s p (addOne e f) := by
  simp only [independent, sum_powerset_insert he, card_insert_of_notMem he, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hh := card_le_card (mem_powerset.mp ht)
    rw [show s.card+1-t.card = s.card-t.card+1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun t ht => ?_
    have hh : e ∉ t := fun h => he (mem_powerset.mp ht h)
    rw [card_insert_of_notMem hh, Nat.succ_sub_succ, pow_succ, addOne]
    ring

end Monitored.Row
