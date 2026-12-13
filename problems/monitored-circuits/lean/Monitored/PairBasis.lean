module

public import Monitored.Matching

/-!
# Two product decompositions of the joint law
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {α D : Type*} [Fintype α] [DecidableEq α] [Fintype D]

def coeff (basis : D → Pair → ℝ) (f : States α → ℝ) (s : α → D) :=
  ∑ x, f x * ∏ i, basis (s i) (x i)

theorem expand (basis : D → Pair → ℝ) (w : α → D → ℝ) (M : α → Table Pair)
    (h : ∀ i a b, M i a b = ∑ z, basis z a * basis z b * w i z)
    (f g : States α → ℝ) :
    bil (productLaw M) f g =
      ∑ s, coeff basis f s * coeff basis g s * ∏ i, w i (s i) := by
  have he (x y : States α) :
      productLaw M x y = ∑ s : α → D, (∏ i, basis (s i) (x i)) *
        (∏ i, basis (s i) (y i)) * ∏ i, w i (s i) := by
    simp only [productLaw,over,of_apply,h]
    rw [Fintype.prod_sum (κ := fun _ => D)]
    simp only [prod_mul_distrib]
  simp only [bil,he,sum_mul,coeff,mul_sum]
  rw [triple_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

def spin (a b : Bool) : ℝ := if a && b then -1 else 1

def walsh (s a : Pair) := spin s.1 a.1 * spin s.2 a.2 / 4

def touched (s : Pair) : Bool := s.1 || s.2

theorem refresh_expand (p : ℝ) (a b : Pair) :
    refresh p a b = ∑ s, walsh s a * walsh s b * (if touched s then 1-p else 1) := by
  rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;>
    simp [refresh,Fintype.sum_prod_type,walsh,touched,spin] <;> ring

abbrev Mode := Pair × Bool

def wave (s : Mode) (a : Pair) : ℝ :=
  ((if s.1 = a then 1 else 0) + (if s.1 = a.swap then if s.2 then -1 else 1 else 0)) / 4

theorem swap_expand (p : ℝ) (a b : Pair) :
    swap p a b = ∑ s, wave s a * wave s b * (if s.2 then 1-2*p else 1) := by
  rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;>
    simp [swap,Fintype.sum_prod_type,wave] <;> ring

theorem swap_bil (p : α → ℝ) (f g : States α → ℝ) :
    bil (productLaw (fun i => swap (p i))) f g =
      ∑ s : α → Mode, coeff wave f s * coeff wave g s *
        ∏ i, (if (s i).2 then 1-2*p i else 1) :=
  expand wave (fun i z => if z.2 then 1-2*p i else 1) _ (fun _ => swap_expand _) f g

theorem refresh_bil (p : α → ℝ) (f g : States α → ℝ) :
    bil (productLaw (fun i => refresh (p i))) f g =
      ∑ s : States α, coeff walsh f s * coeff walsh g s *
        ∏ i, (if touched (s i) then 1-p i else 1) :=
  expand walsh (fun i z => if touched z then 1-p i else 1) _ (fun _ => refresh_expand _) f g

end Monitored.Exclusion
