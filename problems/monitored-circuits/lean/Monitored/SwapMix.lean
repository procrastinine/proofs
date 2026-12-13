module

public import Monitored.PairBasis
public import Monitored.PowerMean

/-!
# Resolvent comparison for a matching
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {α : Type*} [Fintype α] [DecidableEq α]

def degree {D : Type*} (s : Finset α) (b : D → Bool) (a : α → D) :=
  (s.filter fun i => b (a i)).card

def rate (s : Finset α) (p : ℝ) (i : α) := if i ∈ s then p else 0

theorem factors {D : Type*} (s : Finset α) (b : D → Bool) (a : α → D) (p q : ℝ) :
    (∏ i, if b (a i) then 1-q*rate s p i else 1) = (1-q*p)^degree s b a := by
  unfold degree
  rw [← prod_const]
  have he (i : α) : (if b (a i) then 1-q*rate s p i else 1) =
      if i ∈ s.filter (fun j => b (a j)) then 1-q*p else 1 := by
    by_cases hi : i ∈ s <;> by_cases hb : b (a i) <;> simp [rate,hi,hb]
  simp only [he,← prod_filter]
  congr 1
  ext
  simp

theorem swap_mix (s : Finset α) (f : States α → ℝ) (t x : ℝ) :
    score (productLaw (fun i => swap (rate s (t/4*x) i))) f =
      mix (coeff wave f) (degree s Prod.snd) (t/2) x := by
  simp only [score,swap_bil,mix,sq]
  refine sum_congr rfl fun a _ => ?_
  rw [factors s Prod.snd a,show (2*(t/4*x)) = t/2*x by ring]

theorem refresh_mix (s : Finset α) (f : States α → ℝ) (t c x : ℝ) :
    score (productLaw (fun i => refresh (c * rate s (t/4*x) i))) f =
      mix (coeff walsh f) (degree s touched) (c*t/4) x := by
  simp only [score,refresh_bil,mix,sq]
  refine sum_congr rfl fun a _ => ?_
  rw [factors s touched a,show c*(t/4*x) = c*t/4*x by ring]

def swapR (s : Finset α) (f : States α → ℝ) (t : ℝ) :=
  ∑ a, coeff wave f a ^ 2 / (1+t*degree s Prod.snd a)

def freshR (s : Finset α) (f : States α → ℝ) (t : ℝ) :=
  ∑ a, coeff walsh f a ^ 2 / (1+t*degree s touched a)

theorem match_resolvent {s : Finset α} {f : States α → ℝ} {m : ℕ}
    (hf : YesNo f) (htest : ∀ i ∈ s, HasPatch f i m)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : ℝ) :
    swapR s (f - fun _ => c) (t/2) ≤ 2 * freshR s (f - fun _ => c) (slow m*t/4) := by
  have hs := slow_pos m
  apply compare_mix _ _ _ _ (by positivity) (by linarith) (by positivity)
    (by linarith [mul_le_of_le_one_left ht (slow_le m)])
  intro x hx
  rw [← swap_mix,← refresh_mix]
  refine matching_centered hf (fun i => ?_) (fun i => ?_) (fun i hu => htest i ?_) c
  · unfold rate
    have := hx.1
    split <;> positivity
  · unfold rate
    split
    · linarith [mul_le_of_le_one_right ht hx.2]
    · norm_num
  · by_contra hi
    simp [rate,hi] at hu

end Monitored.Exclusion
