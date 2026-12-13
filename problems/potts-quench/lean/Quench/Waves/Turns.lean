module

public import Quench.Waves.Action
public import Quench.Rapidities.Candidate

/-!
# The winding phase from the logarithmic Bethe equations
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}

variable {γ c a b x y : ℝ} {u : Fin n → ℝ}

def circle (x : ℝ) := Complex.exp (2 * (Real.pi : ℂ) * x * Complex.I)

@[simp] theorem circle_zero : circle 0 = 1 := by simp [circle]

@[simp] theorem circle_one : circle 1 = 1 := by simp [circle]

@[simp] theorem circle_half : circle (1/2) = -1 := by
  rw [circle]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem circle_ne (x : ℝ) : circle x ≠ 0 := Complex.exp_ne_zero _

theorem circle_add (x y : ℝ) : circle (x+y) = circle x * circle y := by
  simp only [circle,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]

theorem circle_neg (x : ℝ) : circle (-x) = (circle x)⁻¹ := by simp [circle,Complex.exp_neg]

theorem circle_pow (n : ℕ) (x : ℝ) : circle (n*x) = circle x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,circle_add,ih,pow_succ]

@[simp] theorem circle_nat (n : ℕ) : circle n = 1 := by simpa using circle_pow n 1

theorem circle_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    circle (∑ i ∈ s, f i) = ∏ i ∈ s, circle (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,circle_add,ih]

theorem seamPhase_zero (c : ℝ) : seamPhase c 0 = circle c := by simp [seamPhase,circle]

theorem circle_quantum (i : Fin n) : circle (quantum i) = (-1 : ℂ)^(n-1) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i.isLt)
  rw [show quantum i = (i.val:ℝ) + ↑(n-1 : ℕ)*(-(1/2)) by
    rw [quantum,Nat.cast_sub hn,Nat.cast_one]; ring]
  rw [circle_add,circle_nat,one_mul,circle_pow,circle_neg,circle_half]
  norm_num

/-- Plane and pair factors for a list of real rapidities. -/
def waves (γ : ℝ) (u : Fin n → ℝ) : Packet n where
  a i := circle (phaseAngle γ (1/2) (u i))
  r i j := -circle (phaseAngle γ 1 (u j - u i))

theorem waves_reciprocal (γ : ℝ) (u : Fin n → ℝ) (i j : Fin n) :
    (waves γ u).r i j * (waves γ u).r j i = 1 := by
  simp only [waves,neg_mul_neg,← circle_add]
  rw [← neg_sub (u j) (u i),phaseAngle_odd _ _ _,add_neg_cancel,circle_zero]

theorem waves_around (i : Fin n) (hi : ray γ u (u i) = quantum i + c) :
    (waves γ u).a i ^ (2*n) * ∏ j ∈ univ.erase i, (waves γ u).r i j = seamPhase c 0 := by
  let f j := phaseAngle γ 1 (u j-u i)
  have h₀ : f i = 0 := by simp [f,phaseAngle]
  have he : (∑ j ∈ univ.erase i, f j) = -∑ j, phaseAngle γ 1 (u i-u j) := by
    have hs := add_sum_erase univ f (mem_univ i)
    rw [h₀,zero_add] at hs
    rw [hs,← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [← phaseAngle_odd _ _ _,neg_sub]
  have hw : (∏ j ∈ univ.erase i, (waves γ u).r i j) =
      (-1 : ℂ)^(n-1) * circle (∑ j ∈ univ.erase i, f j) := by
    simp only [waves,neg_eq_neg_one_mul (circle _),prod_mul_distrib,prod_const,
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,circle_sum,f]
  rw [hw,he,seamPhase_zero]
  change circle (phaseAngle γ (1/2) (u i)) ^ (2*n) * _ = _
  rw [← circle_pow,mul_left_comm,← circle_add,Nat.cast_mul,Nat.cast_ofNat,← sub_eq_add_neg]
  change (-1:ℂ)^(n-1) * circle (ray γ u (u i)) = _
  rw [hi,circle_add,circle_quantum,← mul_assoc,← mul_pow]
  simp

end Quench.Bethe
end
