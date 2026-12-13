module

public import Mbl.Heisenberg.Locality.Exponential
public import Mbl.Heisenberg.Thermal.Imaginary

/-!
# Truncating a nearest-neighbour interaction

Keeping only the terms on bonds internal to a window gives an operator
supported inside it. Passing from one window to the next adds at most two
terms. They commute with every observable supported one step farther in.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset
open scoped Matrix.Norms.L2Operator

def region (p : ℤ) (r : ℕ) : Finset ℤ := Finset.Icc (p-r) (p+r)

@[simp] lemma mem_region {p i : ℤ} {r : ℕ} :
    i ∈ region p r ↔ p-r ≤ i ∧ i ≤ p+r := Finset.mem_Icc

lemma region_mono (p : ℤ) {r s : ℕ} (h : r ≤ s) : region p r ⊆ region p s := by
  intro i hi
  rw [mem_region] at hi ⊢
  omega

structure Interaction (Λ : Finset ℤ) (J : ℝ) where
  term : ℤ → Op Λ
  support : ∀ i, Supported {i,i+1} (term i)
  bound : ∀ i, ‖term i‖ ≤ J
  vanishes : ∀ i, i ∉ Λ → term i = 0

variable {Λ : Finset ℤ} {J : ℝ}

namespace Interaction

def generator (F : Interaction Λ J) : Op Λ := ∑ i ∈ Λ, F.term i

def window (F : Interaction Λ J) (p : ℤ) (r : ℕ) : Op Λ :=
  ∑ i ∈ Finset.Ico (p-r) (p+r), F.term i

variable (F : Interaction Λ J) (p : ℤ) (r : ℕ)

lemma window_norm : ‖F.window p r‖ ≤ 2*r*J := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ J (fun i _ => F.bound i)).trans_eq ?_)
  rw [nsmul_eq_mul,Int.card_Ico,show (p+(r:ℤ)-(p-r)).toNat = 2*r by omega]
  push_cast
  rfl

lemma window_supported : Supported (region p r) (F.window p r) := by
  refine Supported.sum _ fun i hi => (F.support i).mono ?_
  rw [mem_Ico] at hi
  intro j hj
  rw [mem_region]
  simp only [mem_insert, mem_singleton] at hj
  omega

lemma imag_window_supported {X : Op Λ} (hX : Supported (region p r) X) (t : ℝ) :
    Supported (region p r) (imag (F.window p r) X t) := by
  rw [imag, ← Complex.coe_smul, ← Complex.coe_smul]
  exact ((((F.window_supported p r).smul _).exp.mul hX).mul
    ((F.window_supported p r).smul _).exp)

lemma window_full (r₀ : ℕ) : ∃ r : ℕ, r₀ ≤ r ∧ F.window p r = F.generator := by
  let r := r₀ + (∑ i ∈ Λ, (i-p).natAbs) + 1
  have hΛ : Λ ⊆ Finset.Ico (p-r) (p+r) := by
    intro i hi
    have h := Finset.single_le_sum (f := fun j : ℤ => (j-p).natAbs)
      (s := Λ) (fun _ _ => Nat.zero_le _) hi
    rw [mem_Ico]
    unfold r
    omega
  exact ⟨r,by unfold r; omega, (sum_subset hΛ (fun i _ hi => F.vanishes i hi)).symm⟩

lemma window_diff : F.window p r - F.window p (r+1) =
    -(F.term (p-r-1) + F.term (p+r)) := by
  have he : Finset.Ico (p-↑(r+1)) (p+↑(r+1)) =
      insert (p-r-1) (insert (p+r) (Finset.Ico (p-r) (p+r))) := by
    ext i
    simp only [mem_Ico,mem_insert]
    omega
  rw [window,window,he,Finset.sum_insert,Finset.sum_insert]
  · abel
  · simp
  · simp only [mem_insert,mem_Ico]
    omega

lemma window_diff_norm : ‖F.window p r - F.window p (r+1)‖ ≤ 2*J := by
  rw [window_diff,norm_neg,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (F.bound _) (F.bound _))

lemma window_diff_commute {X : Op Λ} (hX : Supported (region p r) X) :
    Commute (F.window p (r+1) - F.window p (r+1+1)) X := by
  rw [window_diff]
  refine Commute.neg_left (Commute.add_left
    ((F.support _).commute hX ?_) ((F.support _).commute hX ?_)) <;>
    rw [Finset.disjoint_left] <;> intro i hi hi' <;>
    simp only [mem_insert,mem_singleton,mem_region] at hi hi' <;> omega

end Interaction

end Mbl.Heisenberg.Thermal
