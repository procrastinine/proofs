module

public import Squeezing.SpinBath
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
# Gaussian upper bounds on even moments of a polarized product

Conditioning on all but one spin replaces a charge factor by a first
difference. For odd powers a symmetric estimate on this difference gives
the same moment recursion as for a centred Gaussian of variance $N/4$,
with equality at the second moment.
-/

noncomputable section
namespace Squeezing.BinomialMoment

open Exchange SpinBath Finset

def C : ℕ → ℝ
  | 0 => 1
  | k+1 => (2*(k:ℝ)+1)/4 * C k

theorem C_pos (k : ℕ) : 0 < C k := by
  induction k with
  | zero => simp [C]
  | succ k ih => rw [C]; positivity

private theorem pair (x y : ℝ) (i j k : ℕ) (h : i+j = 2*k) :
    x^i*y^j + y^i*x^j ≤ x^(2*k) + y^(2*k) := by
  calc
    _ ≤ |x^i*y^j| + |y^i*x^j| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ |x|^(2*k) + |y|^(2*k) := by
      rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_pow,←h,pow_add,pow_add]
      rcases le_total |x| |y| with he|he
      · nlinarith only [mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) he i))
          (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) he j))]
      · nlinarith only [mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) he i))
          (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) he j))]
    _ = _ := by rw [pow_mul,pow_mul,pow_mul,pow_mul,sq_abs,sq_abs]

theorem odd_difference (k : ℕ) (x y : ℝ) (h : x-y = 1) :
    (x^(2*k+1)-y^(2*k+1))/2 ≤
      (2*(k:ℝ)+1)/4*x^(2*k) + (2*(k:ℝ)+1)/4*y^(2*k) := by
  have h₁ := geom_sum₂_mul x y (2*k+1)
  have h₂ := geom_sum₂_mul y x (2*k+1)
  rw [h,mul_one] at h₁
  rw [show y-x = -1 by linarith,mul_neg_one] at h₂
  have hs := sum_le_sum (s := range (2*k+1)) (fun i hi =>
    pair x y i (2*k+1-1-i) k (by have := mem_range.mp hi; omega))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  simp only [Nat.add_sub_cancel] at h₁ h₂
  push_cast at hs
  linarith

/-- A finite difference bound transfers to a sum over all $2^N$
computational configurations. -/
theorem transfer (N : ℕ) (f g : ℝ → ℝ) (h : ∀ x y, x-y = 1 → (f x-f y)/2 ≤ g x+g y) :
    (∑ x : Config N, (bathCharge x / 2) * f (bathCharge x / 2)) ≤
      N * ∑ x : Config N, g (bathCharge x / 2) := by
  cases N with
  | zero => simp [bathCharge]
  | succ n =>
    let s (i : Fin (n+1)) (x : Config (n+1)) := (if x i then (1:ℝ) else -1)/2
    have hs (x : Config (n+1)) : bathCharge x / 2 = ∑ i, s i x := by
      rw [bathCharge,sum_div]
    have hi (i : Fin (n+1)) :
        (∑ x : Config (n+1), s i x * f (bathCharge x / 2)) ≤
          ∑ x : Config (n+1), g (bathCharge x / 2) := by
      let T := Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) i
      rw [←T.sum_comp (fun x => s i x * f (bathCharge x / 2)),
          ←T.sum_comp (fun x => g (bathCharge x / 2)),
          Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,
          ←sum_add_distrib,←sum_add_distrib]
      apply sum_le_sum
      intro x _
      let a := i.insertNth (α := fun _ => Bool) true x
      let b := i.insertNth (α := fun _ => Bool) false x
      have h₁ : s i a = 1/2 := by simp [s,a]
      have h₂ : s i b = -1/2 := by simp [s,b]
      have h₃ : bathCharge a / 2 - bathCharge b / 2 = 1 := by
        simp [a,b,charge_insert]
        ring
      change s i a * f (bathCharge a / 2) + s i b * f (bathCharge b / 2) ≤
        g (bathCharge a / 2) + g (bathCharge b / 2)
      rw [h₁,h₂]
      linarith only [h _ _ h₃]
    calc
      _ = ∑ x : Config (n+1), ∑ i, s i x * f (bathCharge x / 2) := by
        apply sum_congr rfl
        intro x _
        rw [←sum_mul,←hs]
      _ = ∑ i, ∑ x : Config (n+1), s i x * f (bathCharge x / 2) := sum_comm
      _ ≤ ∑ _i : Fin (n+1), ∑ x : Config (n+1), g (bathCharge x / 2) :=
        sum_le_sum fun i _ => hi i
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The unnormalized recurrence has the Gaussian coefficient. -/
theorem recurrence (N k : ℕ) :
    (∑ x : Config N, (bathCharge x/2)^(2*(k+1))) ≤
      (2*(k:ℝ)+1)/4 * N * ∑ x : Config N, (bathCharge x/2)^(2*k) := by
  have ht := transfer N (fun x => x^(2*k+1))
    (fun x => (2*(k:ℝ)+1)/4 * x^(2*k)) (odd_difference k)
  rw [←mul_sum,←mul_assoc,mul_comm (N:ℝ)] at ht
  simp_rw [show 2*(k+1) = 2*k+1+1 by omega,pow_succ' _ (2*k+1)]
  exact ht

theorem even {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (∑ x : Config N, (bathCharge x/2)^(2*k))/(2:ℝ)^N ≤ C k * (N:ℝ)^k := by
  induction k with
  | zero =>
    simp [C,Config]
  | succ k ih =>
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    apply (div_le_div_of_nonneg_right (recurrence N k) (by positivity : 0 ≤ (2:ℝ)^N)).trans
    rw [mul_div_assoc,C,pow_succ (N:ℝ)]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (by apply le_of_eq; ring)

theorem second (N : ℕ) :
    (∑ x : Config N, (bathCharge x/2)^2)/(2:ℝ)^N = (N:ℝ)/4 := by
  have hu := transfer N (fun x => x) (fun _ => 1/4) (fun x y h => by linarith)
  have hl := transfer N (fun x => -x) (fun _ => -1/4) (fun x y h => by linarith)
  have hc : Fintype.card (Config N) = 2^N := by simp [Config]
  rw [sum_const,card_univ,hc,nsmul_eq_mul] at hu hl
  simp only [mul_neg,sum_neg_distrib,←sq,Nat.cast_pow,Nat.cast_ofNat] at hu hl
  apply (div_eq_iff (by positivity : (2:ℝ)^N ≠ 0)).mpr
  linarith

end Squeezing.BinomialMoment
