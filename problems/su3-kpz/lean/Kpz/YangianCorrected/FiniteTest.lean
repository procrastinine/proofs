import Kpz.YangianCorrected.Differences
import Kpz.YangianCorrected.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A finite criterion for locally corrected spin charges

The cubic relation need only be tested where at most three active corrections
together cross every interior cut. The proof works at fixed values of the
coefficients. It therefore applies to independently varied corrections as
soon as all restrictions to these small subfamilies have passed the test.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

namespace Chain

variable {ι A : Type*} [Ring A] (C : Chain ι A)
  {s t : Finset ι} {m n k r : ℕ}

open Finset

/-- A set of active corrections crosses every interior cut. -/
def Covers (m n : ℕ) (s : Finset ι) : Prop :=
  Ioo m n ⊆ s.biUnion fun i => Ioo (C.lo i) (C.hi i)

/-- The defining relation in doubled coordinates. -/
def Passes (m n : ℕ) (s : Finset ι) : Prop :=
  residual (total C.site m n) (C.charge m n s) = 0

theorem width_of_cover (hc : C.Covers m n s) (hw : ∀ i ∈ s, C.hi i - C.lo i ≤ r) :
    n - m ≤ s.card * (r-1) + 1 := by
  have h : (Ioo m n).card ≤ s.card * (r-1) := calc
    _ ≤ _ := card_le_card hc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i ∈ s, (r-1) :=
      sum_le_sum fun i hi => by rw [Nat.card_Ioo]; exact Nat.sub_le_sub_right (hw i hi) 1
    _ = _ := sum_const_nat fun _ _ => rfl
  rw [Nat.card_Ioo] at h
  omega

theorem of_severed (hm : m ≤ k) (hn : k ≤ n) (hs : C.Inside m n s)
    (hk : k ∉ s.biUnion fun i => Ioo (C.lo i) (C.hi i))
    (hl : ∀ t ⊆ s, C.Inside m k t → C.Passes m k t)
    (hr : ∀ t ⊆ s, C.Inside k n t → C.Passes k n t) : C.Passes m n s := by
  let P := fun i => C.hi i ≤ k
  have h₁ : C.Inside m k (s.filter P) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact ⟨(hs i hi).1, h⟩
  have h₂ : C.Inside k n (s.filter (fun i => ¬P i)) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    refine ⟨le_of_not_gt fun hw => hk ?_, (hs i hi).2⟩
    exact mem_biUnion.mpr ⟨i, hi, mem_Ioo.mpr ⟨hw, lt_of_not_ge h⟩⟩
  have a := hl _ (filter_subset P s) h₁
  have b := hr _ (filter_subset _ s) h₂
  unfold Passes at *
  rw [charge, ← sum_filter_add_sum_filter_not s P C.term, C.residual_join hm hn h₁ h₂,
    a, b, add_zero]

theorem of_sparse (hmn : m ≤ n) (hs : C.Inside m n s)
    (ht : ∀ a b, m ≤ a → a ≤ b → b ≤ n → ∀ t ⊆ s, C.Inside a b t →
      t.card ≤ 3 → C.Covers a b t → C.Passes a b t) : C.Passes m n s := by
  suffices h : ∀ d a b, b - a = d → m ≤ a → a ≤ b → b ≤ n →
      ∀ t ⊆ s, C.Inside a b t → C.Passes a b t from
    h (n-m) m n rfl le_rfl hmn le_rfl s (by rfl) hs
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hd hma hab hbn t ht' hit
    apply (degree_residual (total C.site a b)).sum_zero (ordered C.site a b) C.term t
    intro u hu hcard
    have hi : C.Inside a b u := fun i hi => hit i (hu hi)
    by_cases hc : C.Covers a b u
    · exact ht a b hma hab hbn u (hu.trans ht') hi hcard hc
    obtain ⟨k,hk,hsplit⟩ := not_subset.mp hc
    obtain ⟨hak,hkb⟩ := mem_Ioo.mp hk
    apply C.of_severed hak.le hkb.le hi hsplit
    · exact fun v hv => ih (k-a) (by omega) a k rfl hma hak.le (hkb.le.trans hbn)
        v (hv.trans (hu.trans ht'))
    · exact fun v hv => ih (b-k) (by omega) k b rfl (hma.trans hak.le) hkb.le hbn
        v (hv.trans (hu.trans ht'))

/-- For range at most `r`, every longer interval follows from the
rank-one relations on intervals of at most `3*(r-1)+1` sites. -/
theorem finite_test (hmn : m ≤ n) (hs : C.Inside m n s)
    (hw : ∀ i ∈ s, C.hi i - C.lo i ≤ r)
    (ht : ∀ a b, m ≤ a → a ≤ b → b ≤ n → b-a ≤ 3*(r-1)+1 →
      ∀ t ⊆ s, C.Inside a b t → t.card ≤ 3 → C.Passes a b t) : C.Passes m n s := by
  refine C.of_sparse hmn hs fun a b hma hab hbn t hts hi hcard hc =>
    ht a b hma hab hbn ?_ t hts hi hcard
  exact (C.width_of_cover hc (fun i h => hw i (hts h))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1)

end Chain

end Kpz.Yangian.Corrected

