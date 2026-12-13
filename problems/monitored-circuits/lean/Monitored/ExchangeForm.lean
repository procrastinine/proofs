module

public import Monitored.SwapMix

/-!
# A variational bound by completing squares
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {α : Type*} [Fintype α] [DecidableEq α]

def inner (f g : States α → ℝ) := (∑ x, f x * g x) / 4^Fintype.card α

def flip (s : Finset α) (x : States α) (i : α) := if i ∈ s then (x i).swap else x i

theorem flip_law (s : Finset α) (x y : States α) :
    productLaw (fun i => swap (rate s 1 i)) x y =
      if flip s x = y then (1/4)^Fintype.card α else 0 := by
  have he (i : α) : swap (rate s 1 i) (x i) (y i) =
      if flip s x i = y i then 1/4 else 0 := by
    by_cases hi : i ∈ s <;> simp [swap,rate,flip,hi]
  simp [productLaw,over,he,prod_ite_zero,funext_iff]

theorem flip_bil (s : Finset α) (f g : States α → ℝ) :
    bil (productLaw (fun i => swap (rate s 1 i))) f g = inner f (g ∘ flip s) := by
  simp only [bil,flip_law,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,← mul_sum,
    inner,Function.comp_apply,div_pow,one_pow]
  ring

theorem inner_formula (f g : States α → ℝ) :
    inner f g = ∑ a, coeff wave f a * coeff wave g a := by
  have he := flip_bil ∅ f g
  have h : flip (∅ : Finset α) = id := by ext x i <;> simp [flip]
  rw [swap_bil,h,Function.comp_id] at he
  simpa [rate] using he.symm

def loss (i : α) (g : States α → ℝ) := inner g g - inner g (g ∘ flip {i})

theorem loss_formula (i : α) (g : States α → ℝ) :
    loss i g = ∑ a : α → Mode, if (a i).2 then 2 * coeff wave g a ^ 2 else 0 := by
  rw [loss,inner_formula,← flip_bil,swap_bil,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he : (∏ j, if (a j).2 then 1 - 2 * rate {i} 1 j else 1) =
      if (a i).2 then -1 else 1 := by
    rw [prod_eq_single i]
    · norm_num [rate]
    · intro j _ hj
      simp [rate,hj]
    · simp
  rw [he]
  split <;> ring

theorem loss_nonneg (i : α) (g : States α → ℝ) : 0 ≤ loss i g := by
  rw [loss_formula]
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem energy_formula (s : Finset α) (g : States α → ℝ) :
    (∑ i ∈ s, loss i g) = ∑ a, 2 * degree s Prod.snd a * coeff wave g a ^ 2 := by
  simp only [loss_formula]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,degree]
  ring

theorem complete_square {x y d : ℝ} (hd : 0 < d) :
    2 * (x*y) - y*y - (d-1)*y^2 ≤ x^2 / d := by
  rw [le_div_iff₀ hd]
  linarith only [sq_nonneg (x-d*y)]

theorem variational (s : Finset α) (f g : States α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    2 * inner f g - inner g g - t * (∑ i ∈ s, loss i g) ≤ swapR s f (t/2) := by
  simp only [inner_formula,energy_formula,mul_sum,← sum_sub_distrib,swapR]
  refine sum_le_sum fun a _ => ?_
  let n : ℝ := degree s Prod.snd a
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh := complete_square (x := coeff wave f a) (y := coeff wave g a)
    (d := 1+t/2*n) (by positivity)
  have hl : t/2*n ≤ 2*t*n := mul_le_mul_of_nonneg_right (by linarith) hn
  unfold n at hh hl
  linarith only [hh,mul_le_mul_of_nonneg_right hl (sq_nonneg (coeff wave g a))]

end Monitored.Exclusion
