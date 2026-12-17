import Kpz.YangianBoundary.Range

/-!
# Local windows around a cut of an arbitrary finite-range interaction

The boundary of a window contains at most w terms on either side.
Growing by w sites at a time ensures that each increment commutes
with the interaction two stages earlier.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

namespace FiniteRange

variable {d n p r w : ℕ} {K : ℝ}

def box (n p r : ℕ) := univ.filter (fun i : Fin n => p ≤ i.val+r ∧ i.val < p+r)

def shell (n p r w : ℕ) := box n p (r+w) \ box n p r

lemma mem_box {i : Fin n} : i ∈ box n p r ↔ p ≤ i.val+r ∧ i.val < p+r := by simp [box]

lemma mem_shell {i : Fin n} : i ∈ shell n p r w ↔
    (p ≤ i.val + (r+w) ∧ i.val < p+r+w) ∧ ¬(p ≤ i.val+r ∧ i.val < p+r) := by
  rw [shell,Finset.mem_sdiff,mem_box,mem_box,add_assoc]

lemma shell_size (n p r w : ℕ) : (shell n p r w).card ≤ 2*w := by
  calc
    _ ≤ (Ico (p-(r+w)) (p-r) ∪ Ico (p+r) (p+r+w)).card := by
      refine card_le_card_of_injOn Fin.val (fun i hi => ?_) Fin.val_injective.injOn
      rw [Finset.mem_coe,mem_shell] at hi
      simp only [Finset.mem_coe,Finset.mem_union, Finset.mem_Ico]
      omega
    _ ≤ _ := (card_union_le _ _).trans (by rw [Nat.card_Ico,Nat.card_Ico]; omega)

def window (p : ℕ) (A : Fin n → Obs d n) (r : ℕ) := ∑ i ∈ box n p r, A i

lemma initial (p : ℕ) (A : Fin n → Obs d n) : window p A 0 = 0 := by
  have h : box n p 0 = ∅ := by ext i; simp [mem_box]
  rw [window,h,sum_empty]

lemma terminal (A : Fin n → Obs d n) (hp : p ≤ n) (hr : n ≤ r) :
    window p A r = ∑ i, A i := by
  have h : box n p r = univ := by ext i; simp only [mem_box, mem_univ, iff_true]; omega
  rw [window,h]

lemma increment (A : Fin n → Obs d n) (p r w : ℕ) :
    window p A r - window p A (r+w) = -∑ i ∈ shell n p r w, A i := by
  have h : box n p r ⊆ box n p (r+w) := by
    intro i hi
    rw [mem_box] at hi ⊢
    omega
  rw [shell, sum_sdiff_eq_sub h, neg_sub]
  rfl

def Agree (p w : ℕ) (A B : Fin n → Obs d n) : Prop :=
  ∀ i ∉ box n p w, A i = B i

variable {A B : Fin n → Obs d n}

lemma Agree.symm (h : Agree p w A B) : Agree p w B A := fun i hi => (h i hi).symm

lemma Agree.step (h : Agree p w A B) (hr : w ≤ r) :
    window p A r - window p A (r+w) = window p B r - window p B (r+w) := by
  rw [increment,increment]
  exact congrArg Neg.neg (sum_congr rfl fun i hi => h i (by
    rw [mem_shell] at hi
    rw [mem_box]
    omega))

variable (h : FiniteRange A w K)

include h

omit h in
theorem tail_gap (p k : ℕ) (A : Fin n → Obs d n) (w : ℕ) : Agree p w (tail w A k) (gap w A k p) := by
  intro i hi
  rw [mem_box] at hi
  rw [gap,retain,ite_eq_left (by omega : i.val < p ∨ p ≤ i.val+1-w)]

theorem window_before (p r : ℕ) : Before (p+r) (window p A r) :=
  Avoid.sum _ _ fun i hi => (h.before i).weaken (mem_box.mp hi).2

theorem window_after (p r : ℕ) : After (p-(r+w)) (window p A r) := by
  refine Avoid.sum _ _ fun i hi => (h.after i).weaken ?_
  rw [mem_box] at hi
  omega

theorem window_norm (p r : ℕ) :
    ‖window p A r - window p A (r+w)‖ ≤ (2*w:ℝ) * K := by
  rw [increment,norm_neg]
  exact (h.bound _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast shell_size n p r w) h.nonneg)

theorem window_comm [NeZero d] (p r : ℕ) :
    Commute (window p A r) (window p A (r+w) - window p A (r+w+w)) := by
  rw [increment]
  refine Commute.neg_right (Commute.sum_left _ _ _ fun i hi =>
    Commute.sum_right _ _ _ fun j hj => ?_)
  rw [mem_box] at hi
  rw [mem_shell] at hj
  rcases le_total (i.val+w) j.val with e|e
  · exact h.separated e
  by_cases hf : i.val+w = j.val
  · exact h.separated hf.le
  exact (h.separated (by omega : j.val + w ≤ i.val)).symm

end FiniteRange
end Kpz.ThermalState
