module

public import Squeezing.GraphSpinSparseDiagonal

@[expose] public section

/-!
# A highest-weight bound from the field of the reversed spins
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open ProductEnergy (raising)
variable {v : Space N} {x : Config N} {i : Fin N}

theorem action (hs : B.IsSymm) (b : ℝ) (v : Space N) (x : Config N) :
    (comm (raising N) (component Z B) v - (b:ℂ) • raising N v) x =
      ∑ i, (coefficient B b (reversed x) i:ℂ) * input v x i := by
  change raising N (component Z B v) x - component Z B (raising N v) x -
    (b:ℂ)*raising N v x = _
  rw [energy_apply,raising_apply,raising_apply,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : x i with
  | false => simp [input,h]
  | true =>
    rw [←coefficient_eq hs h]
    simp only [input,h,ite_true,energy_apply,Complex.ofReal_sub,sub_mul]

theorem coordinate_bound (hs : B.IsSymm) (b : ℝ) (v : Space N) (x : Config N)
    (hl : (reversed x).card ≤ l) :
    ‖(comm (raising N) (component Z B) v - (b:ℂ) • raising N v) x‖^2 ≤
      (2 * profile B l + rowMismatch B b)^2 * ∑ i, ‖input v x i‖^2 := by
  rw [action hs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖coefficient B b (reversed x) i‖) (fun i => ‖input v x i‖)).trans ?_
  rw [←EuclideanSpace.norm_sq_eq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (coefficient_bound B b hl) 2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The subtraction is allowed before restricting to highest weight.
Only l−1 columns can contribute to a matrix element into the next charge. -/
theorem shifted (B : Mat N) (hs : B.IsSymm) (l : ℕ) (b : ℝ)
    {v : Space N} (hq : jz N v = (spin N l:ℂ) • v) :
    ‖comm (raising N) (component Z B) v - (b:ℂ) • raising N v‖ ≤
      Real.sqrt l * (2 * profile B (l-1) + rowMismatch B b) * ‖v‖ := by
  have h₀ := profile_nonneg B (l-1)
  have h₁ : 0 ≤ rowMismatch B b := norm_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    mul_comm (l:ℝ),mul_assoc,←input_sum hq,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases he : ∀ i, input v x i = 0
  · rw [action hs]
    simp [he]
  obtain ⟨i,hi⟩ := not_forall.mp he
  exact coordinate_bound hs b v x (by rw [←input_support hq hi]; omega)

theorem highest_rows (B : Mat N) (hs : B.IsSymm) (l : ℕ) (b : ℝ)
    {v : Space N} (hq : jz N v = (spin N l:ℂ) • v) (hm : raising N v = 0) :
    ‖comm (raising N) (component Z B) v‖ ≤
      Real.sqrt l * (2 * profile B l + rowMismatch B b) * ‖v‖ := by
  have hh := shifted B hs l b hq
  rw [hm,smul_zero,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (profile_mono B (Nat.sub_le l 1)) (by norm_num)) _) (Real.sqrt_nonneg _)) (norm_nonneg _))

theorem highest (B : Mat N) (hs : B.IsSymm) (hc : ∀ i, ∑ j, B i j = 0) (l : ℕ) (b : ℝ)
    {v : Space N} (hq : jz N v = (spin N l:ℂ) • v) (hm : raising N v = 0) :
    ‖comm (raising N) (component Z B) v‖ ≤
      Real.sqrt l * (2 * profile B l + mismatch B b) * ‖v‖ := by
  rw [←rowMismatch_eq B hc]
  exact highest_rows B hs l b hq hm

end Squeezing.GraphSpin.Sparse
