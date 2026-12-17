import Kpz.YangianCorrected.Coproduct
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# Corrected charges in a common observable algebra

Intervals are half-open. We may take any finite list of active corrections,
including arbitrary changes of the single-site coefficients. The only
locality assumption is commutation across disjoint supports.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

attribute [local instance 100] LieRing.ofAssociativeRing
open Axis
variable {A : Type*} [Ring A] {q p j l : Triple A}
variable {ι : Type*}
open Finset

theorem Apart.sum {s : Finset ι} {u : ι → Triple A} (h : ∀ i ∈ s, Apart q (u i)) :
    Apart q (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    intro a b
    rw [Pi.zero_apply, lie_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Covariant.sum {s : Finset ι} {u : ι → Triple A}
    (h : ∀ i ∈ s, Covariant q (u i)) : Covariant q (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact covariant_zero q
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem twist_add_left (q p j : Triple A) :
    twist (q+p) j = twist q j + twist p j := by
  ext i
  cases i <;> simp only [twist, Pi.add_apply] <;> noncomm_ring

theorem twist_sum_right (q : Triple A) (s : Finset ι) (u : ι → Triple A) :
    twist q (∑ i ∈ s, u i) = ∑ i ∈ s, twist q (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    cases i <;> simp [twist]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih]
    ext a
    cases a <;> simp only [twist, Pi.add_apply] <;> noncomm_ring

def total (S : ℕ → Triple A) (m n : ℕ) := ∑ x ∈ Ico m n, S x

def ordered (S : ℕ → Triple A) (m n : ℕ) :=
  ∑ y ∈ Ico m n, twist (total S m y) (S y)

variable {m n k : ℕ} {S : ℕ → Triple A}

theorem total_join (S : ℕ → Triple A) (hm : m ≤ k) (hn : k ≤ n) :
    total S m n = total S m k + total S k n :=
  (sum_Ico_consecutive S hm hn).symm

theorem ordered_join (S : ℕ → Triple A) (hm : m ≤ k) (hn : k ≤ n) :
    ordered S m n = ordered S m k + ordered S k n + twist (total S m k) (total S k n) := by
  unfold ordered
  rw [← sum_Ico_consecutive _ hm hn, add_assoc]
  congr 1
  rw [show total S k n = ∑ i ∈ Ico k n, S i from rfl, twist_sum_right, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [total_join S hm (mem_Ico.mp hi).1, twist_add_left, add_comm]

theorem apart_total (h : ∀ x, m ≤ x → x < n → Apart q (S x)) :
    Apart q (total S m n) :=
  Apart.sum fun i hi => h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2

theorem apart_ordered (h : ∀ x, m ≤ x → x < n → Apart q (S x)) :
    Apart q (ordered S m n) := by
  apply Apart.sum
  intro y hy
  obtain ⟨hm,hn⟩ := mem_Ico.mp hy
  exact (apart_total fun x hx hx' => h x hx (hx'.trans hn)).twist (h y hm hn)

/-- A spin chain and its local vector perturbations. The ring may be
the matrix algebra of one finite box containing all intervals of interest,
with the site operators extended by zero outside the box. -/
structure Chain (ι A : Type*) [Ring A] where
  site : ℕ → Triple A
  term : ι → Triple A
  lo : ι → ℕ
  hi : ι → ℕ
  support : ∀ i, lo i < hi i
  spin : ∀ x, Spin (site x)
  separate : ∀ x y, x < y → Apart (site x) (site y)
  local_site : ∀ i x, x < lo i ∨ hi i ≤ x → Apart (term i) (site x)
  local_term : ∀ i j, hi i ≤ lo j → Apart (term i) (term j)
  vector : ∀ i, Covariant (total site (lo i) (hi i)) (term i)

namespace Chain

variable (C : Chain ι A) {s t : Finset ι}

def Inside (m n : ℕ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, m ≤ C.lo i ∧ C.hi i ≤ n

def charge (m n : ℕ) (s : Finset ι) : Triple A :=
  ordered C.site m n + ∑ i ∈ s, C.term i

theorem spin_total (hmn : m ≤ n) : Spin (total C.site m n) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [total, Ico_self, sum_empty]
    exact covariant_zero _
  | succ n hmn ih =>
    rw [total, sum_Ico_succ_top hmn]
    have a : Apart (total C.site m n) (C.site n) :=
      (apart_total fun x _ hx => (C.separate x n hx).symm).symm
    exact ih.union (C.spin n) a a

theorem vector_ordered (hmn : m ≤ n) :
    Covariant (total C.site m n) (ordered C.site m n) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [ordered, Ico_self, sum_empty]
    exact covariant_zero _
  | succ n hmn ih =>
    rw [ordered, sum_Ico_succ_top hmn, total, sum_Ico_succ_top hmn]
    have a : Apart (total C.site m n) (C.site n) :=
      (apart_total fun x _ hx => (C.separate x n hx).symm).symm
    exact (ih.enlarge (apart_ordered fun x _ hx => (C.separate x n hx).symm)).add
      (Covariant.twist (C.spin_total hmn) (C.spin n) a)

theorem vector_inside {i : ι} (hl : m ≤ C.lo i) (hr : C.hi i ≤ n) :
    Covariant (total C.site m n) (C.term i) := by
  have w := C.support i
  rw [total_join C.site (hl.trans w.le) hr, total_join C.site hl w.le,
    add_comm (total C.site m (C.lo i))]
  exact ((C.vector i).enlarge
    (apart_total fun x _ hx => C.local_site i x (.inl hx)).symm).enlarge
    (apart_total fun x hx _ => C.local_site i x (.inr hx)).symm

theorem vector_charge (hmn : m ≤ n) (hs : C.Inside m n s) :
    Covariant (total C.site m n) (C.charge m n s) :=
  (C.vector_ordered hmn).add
    (.sum fun i hi => C.vector_inside (hs i hi).1 (hs i hi).2)

theorem outside_charge (hx : ∀ x, m ≤ x → x < n → Apart q (C.site x))
    (ht : ∀ i ∈ s, Apart q (C.term i)) : Apart q (C.charge m n s) :=
  (apart_ordered hx).add (.sum ht)

theorem apart_right {b : ℕ} (hs : C.Inside m k s) (hx : k ≤ b) :
    Apart (C.charge m k s) (C.site b) :=
  (C.outside_charge (fun x _ hx' => (C.separate x b (hx'.trans_le hx)).symm)
    fun i hi => (C.local_site i b (.inr ((hs i hi).2.trans hx))).symm).symm

theorem apart_left {b : ℕ} (hs : C.Inside k n s) (hx : b < k) :
    Apart (C.site b) (C.charge k n s) :=
  C.outside_charge (fun x hx' _ => C.separate b x (hx.trans_le hx'))
    fun i hi => (C.local_site i b (.inl (hx.trans_le (hs i hi).1))).symm

theorem apart_charge (hs : C.Inside m k s) (ht : C.Inside k n t) :
    Apart (C.charge m k s) (C.charge k n t) :=
  C.outside_charge (fun _ hx _ => C.apart_right hs hx) fun i hi =>
    (C.outside_charge
      (fun _ _ hx => C.local_site i _ (.inl (hx.trans_le (ht i hi).1)))
      fun j hj => (C.local_term j i ((hs j hj).2.trans (ht i hi).1)).symm).symm

/-- Splitting an interval at a cut crossed by no active correction. -/
theorem residual_join (hm : m ≤ k) (hn : k ≤ n) (hs : C.Inside m k s)
    (ht : C.Inside k n t) :
    residual (total C.site m n)
      (ordered C.site m n + ((∑ i ∈ s, C.term i) + ∑ i ∈ t, C.term i)) =
    residual (total C.site m k) (C.charge m k s) +
      residual (total C.site k n) (C.charge k n t) := by
  rw [total_join C.site hm hn, ordered_join C.site hm hn,
    show ordered C.site m k + ordered C.site k n +
      twist (total C.site m k) (total C.site k n) +
      ((∑ i ∈ s, C.term i) + ∑ i ∈ t, C.term i) =
      C.charge m k s + C.charge k n t +
        twist (total C.site m k) (total C.site k n) from by unfold charge; abel]
  exact residual_union (C.spin_total hm) (C.spin_total hn) (C.vector_charge hm hs)
    (C.vector_charge hn ht)
    (apart_total fun y hy _ => (apart_total fun x _ hx =>
      (C.separate x y (hx.trans_le hy)).symm).symm)
    (apart_total fun _ hy _ => C.apart_right hs hy)
    (apart_total fun _ _ hx => (C.apart_left ht hx).symm).symm
    (C.apart_charge hs ht)


end Chain

end Kpz.Yangian.Corrected

