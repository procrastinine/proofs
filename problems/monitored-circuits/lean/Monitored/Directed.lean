module

public import Monitored.Comparison

/-!
# Energy and stationarity of balanced directed jumps
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {I E : Type*}

def occ (b : Bool) : ℝ := if b then 1 else 0

def jump (i j : I) (g : Bits I → ℝ) (x : Bits I) :=
  occ (x i) * (1 - occ (x j)) * (g x - g (exchange i j x))

def bias (i j : I) (x : Bits I) := occ (x i) - occ (x j)

theorem exchange_exchange (i j : I) : Function.Involutive (exchange i j) := by
  intro x
  ext k
  simp [exchange]

theorem exchange_eq (i j : I) (x : Bits I) (h : x i = x j) : exchange i j x = x := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [exchange,h]
  by_cases hj : k = j
  · subst k
    simp [exchange,h]
  simp [exchange,Equiv.swap_apply_of_ne_of_ne,hi,hj]

theorem jump_pair (i j : I) (g : Bits I → ℝ) (x : Bits I) :
    2 * (jump i j g x * g x + jump i j g (exchange i j x) * g (exchange i j x)) =
    (g x - g (exchange i j x))^2 + bias i j x * g x ^ 2 +
      bias i j (exchange i j x) * g (exchange i j x)^2 := by
  have hi : exchange i j x i = x j := by simp [exchange]
  have hj : exchange i j x j = x i := by simp [exchange]
  by_cases h : x i = x j
  · simp [jump,bias,exchange_eq _ _ _ h,h]
  simp only [jump,bias,hi,hj,exchange_exchange i j x]
  cases hx : x i <;> cases hy : x j <;> simp [hx,hy] at h <;> simp [occ] <;> ring

theorem jump_station (i j : I) (g : Bits I → ℝ) (x : Bits I) :
    jump i j g x + jump i j g (exchange i j x) =
    bias i j x * g x + bias i j (exchange i j x) * g (exchange i j x) := by
  have hi : exchange i j x i = x j := by simp [exchange]
  have hj : exchange i j x j = x i := by simp [exchange]
  simp only [jump,bias,hi,hj,exchange_exchange i j x]
  ring

variable [Fintype I] [DecidableEq I]

theorem exchange_sum (i j : I) (h : Bits I → ℝ) : ∑ x, h (exchange i j x) = ∑ x, h x :=
  Fintype.sum_bijective _ (exchange_exchange i j).bijective _ h fun _ => rfl

theorem jump_energy (i j : I) (g : Bits I → ℝ) :
    pairing (jump i j g) g = price g i j / 2 + pairing (bias i j) (fun x => g x ^ 2) / 2 := by
  have h := sum_congr (s₁ := univ) rfl fun x _ => jump_pair i j g x
  simp only [← mul_sum,sum_add_distrib,
    exchange_sum i j (fun x => jump i j g x * g x),
    exchange_sum i j (fun x => bias i j x * g x ^ 2)] at h
  rw [price_sq,pairing,pairing]
  field_simp
  linarith only [h]

theorem jump_mean (i j : I) (g : Bits I → ℝ) :
    pairing (jump i j g) (fun _ => 1) = pairing (bias i j) g := by
  have h := sum_congr (s₁ := univ) rfl fun x _ => jump_station i j g x
  simp only [sum_add_distrib,exchange_sum i j (jump i j g),
    exchange_sum i j (fun x => bias i j x * g x)] at h
  simp only [pairing,mul_one]
  congr 1
  linarith only [h]

variable [Fintype E] (A : E → Bool → I) (w : E → ℝ)

def Balanced :=
  ∀ i, ∑ e, (if A e false = i then w e else 0) =
    ∑ e, (if A e true = i then w e else 0)

def directed (g : Bits I → ℝ) (x : Bits I) := ∑ e, w e * jump (A e false) (A e true) g x

theorem pairing_sum (D : E → Bits I → ℝ) (g : Bits I → ℝ) :
    pairing (fun x => ∑ e, w e * D e x) g = ∑ e, w e * pairing (D e) g := by
  simp only [pairing,sum_mul,div_eq_mul_inv,mul_sum,mul_assoc]
  rw [sum_comm]

theorem balance_bias (h : Balanced A w) (x : Bits I) :
    ∑ e, w e * bias (A e false) (A e true) x = 0 := by
  have hb (b : Bool) :
      (∑ e, w e * occ (x (A e b))) =
        ∑ i, (∑ e, if A e b = i then w e else 0) * occ (x i) := by
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  simp only [bias,mul_sub,sum_sub_distrib,hb,h _,sub_self]

theorem balance_pairing (h : Balanced A w) (g : Bits I → ℝ) :
    ∑ e, w e * pairing (bias (A e false) (A e true)) g = 0 := by
  rw [← pairing_sum w (fun e => bias (A e false) (A e true))]
  simp [balance_bias A w h,pairing]

theorem stationary (h : Balanced A w) (g : Bits I → ℝ) :
    pairing (directed A w g) (fun _ => 1) = 0 := by
  unfold directed
  rw [pairing_sum w (fun e => jump (A e false) (A e true) g)]
  simp only [jump_mean,balance_pairing A w h]

theorem directed_energy (h : Balanced A w) (g : Bits I → ℝ) :
    pairing (directed A w g) g = paid A (fun e => w e / 2) g := by
  unfold directed
  rw [pairing_sum w (fun e => jump (A e false) (A e true) g)]
  simp only [jump_energy,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div,
    balance_pairing A w h,zero_div,add_zero,paid,div_mul_eq_mul_div]

end Monitored.Exclusion
